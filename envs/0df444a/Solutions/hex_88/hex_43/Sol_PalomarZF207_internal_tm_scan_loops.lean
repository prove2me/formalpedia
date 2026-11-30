-- Prove2me | solution 1 for PalomarZF207.internal_tm_scan_loops
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-27T16:53:42.329252+00:00
-- url     : https://prove2.me/submissions/bdcbdc43-786b-4759-9704-b39abf690088

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_dc.hex_c3.Def_palomar_zf207_internal_tm
import Definitions.hex_a9.hex_d6.Def_palomar_zf207_tm_check
import Definitions.hex_12.hex_92.Def_palomar_zf207_tm_gadgets
import Theorems.hex_73.hex_a3.Thm_PalomarZF207_internal_startup_and_linkedHalts
open PalomarZF207
open PalomarZF207History
open PalomarZF207Internal
open PalomarZF207InternalTM
open PalomarZF207TMCheck
open PalomarZF207TMGadgets
namespace SolInternalTMScanLoops
private theorem pushValue_comp_lift {V : Type} (σ : Nat → Nat) (s : Nat → V) (x : V) :
    (fun i => pushValue s x (lift σ i)) = pushValue (fun i => s (σ i)) x := by
  funext i; cases i <;> rfl
private theorem eval_rename {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (σ : Nat → Nat) (s : Nat → V),
      eval E (rename σ f) s ↔ eval E f (fun i => s (σ i))
  | .bot, _, _ => Iff.rfl
  | .mem _ _, _, _ => Iff.rfl
  | .eq _ _, _, _ => Iff.rfl
  | .and p q, σ, s => by simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .or p q, σ, s => by simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .imp p q, σ, s => by simp only [rename, eval, eval_rename E p σ s, eval_rename E q σ s]
  | .all p, σ, s => by
    constructor
    · intro h x; have hx := (eval_rename E p (lift σ) (pushValue s x)).mp (h x); rwa [pushValue_comp_lift] at hx
    · intro h x; apply (eval_rename E p (lift σ) (pushValue s x)).mpr; rw [pushValue_comp_lift]; exact h x
  | .ex p, σ, s => by
    constructor
    · rintro ⟨x, hx⟩; have hx' := (eval_rename E p (lift σ) (pushValue s x)).mp hx; rw [pushValue_comp_lift] at hx'; exact ⟨x, hx'⟩
    · rintro ⟨x, hx⟩; refine ⟨x, (eval_rename E p (lift σ) (pushValue s x)).mpr ?_⟩; rw [pushValue_comp_lift]; exact hx
private theorem eval_congr_bound {V : Type} (E : V → V → Prop) :
    ∀ (f : Formula) (n : Nat) (s₁ s₂ : Nat → V),
      Bound f n → (∀ i < n, s₁ i = s₂ i) → (eval E f s₁ ↔ eval E f s₂)
  | .bot, _, _, _, _, _ => Iff.rfl
  | .mem i j, _, _, _, ⟨hi, hj⟩, h => by simp only [eval, h i hi, h j hj]
  | .eq i j, _, _, _, ⟨hi, hj⟩, h => by simp only [eval, h i hi, h j hj]
  | .and p q, n, s₁, s₂, ⟨hp, hq⟩, h => by simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .or p q, n, s₁, s₂, ⟨hp, hq⟩, h => by simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .imp p q, n, s₁, s₂, ⟨hp, hq⟩, h => by simp only [eval, eval_congr_bound E p n s₁ s₂ hp h, eval_congr_bound E q n s₁ s₂ hq h]
  | .all p, n, s₁, s₂, hp, h => by
    constructor
    · intro h1 x; exact (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp (h1 x)
    · intro h2 x; exact (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr (h2 x)
  | .ex p, n, s₁, s₂, hp, h => by
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mp hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x, (eval_congr_bound E p (n + 1) (pushValue s₁ x) (pushValue s₂ x) hp (fun i hi => by
        cases i with | zero => rfl | succ k => exact h k (Nat.lt_of_succ_lt_succ hi))).mpr hx⟩
private def pushParams {V : Type} (s : Nat → V) : List V → Nat → V
  | [] => s
  | x :: xs => pushParams (pushValue s x) xs
private def mkParams {V : Type} (env : Nat → V) : Nat → List V
  | 0 => []
  | n + 1 => env n :: mkParams env n
private theorem mkParams_length {V : Type} (env : Nat → V) : ∀ n, (mkParams env n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (mkParams_length env n)
private theorem pushParams_mkParams_ge {V : Type} (env s : Nat → V) :
    ∀ n k, pushParams s (mkParams env n) (n + k) = s k
  | 0, k => by simp [mkParams, pushParams]
  | n + 1, k => by
    rw [show n + 1 + k = n + (k + 1) by omega]
    show pushParams (pushValue s (env n)) (mkParams env n) (n + (k + 1)) = s k
    rw [pushParams_mkParams_ge env (pushValue s (env n)) n (k + 1)]; rfl
private theorem pushParams_mkParams_lt {V : Type} (env s : Nat → V) :
    ∀ n i, i < n → pushParams s (mkParams env n) i = env i
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, i, hi => by
    show pushParams (pushValue s (env n)) (mkParams env n) i = env i
    by_cases hlt : i < n
    · exact pushParams_mkParams_lt env (pushValue s (env n)) n i hlt
    · have heq : i = n := by omega
      rw [heq]; simpa [pushValue] using pushParams_mkParams_ge env (pushValue s (env n)) n 0
private theorem eval_allPrefix {V : Type} (E : V → V → Prop) :
    ∀ (n : Nat) (f : Formula) (s : Nat → V) (xs : List V),
      xs.length = n → eval E (allPrefix n f) s → eval E f (pushParams s xs)
  | 0, _, _, [], _, h => h
  | n + 1, f, s, x :: xs, hlen, h =>
    eval_allPrefix E n f (pushValue s x) xs (Nat.succ.inj hlen) (h x)
section ZFModel
set_option linter.unusedSectionVars false
private class ZFC (V : Type) (E : outParam (V → V → Prop)) : Prop where
  m : Model E
  ne : Nonempty V
variable {V : Type} {E : V → V → Prop} [hZFC : ZFC V E]
private abbrev NO {V : Type} := @NatObject V
private theorem ax_ext {a b : V}
    (h1 : ∀ z, E z a → E z b) (h2 : ∀ z, E z b → E z a) : a = b := by
  have hAx : Axiom fixedExt := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  exact hZFC.m fixedExt hAx (fun _ => Classical.choice hZFC.ne) a b h1 h2
private theorem ax_empty : ∃ z, Empty E z := by
  have hAx : Axiom fixedEmpty := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  exact hZFC.m fixedEmpty hAx (fun _ => Classical.choice hZFC.ne)
private theorem ax_pair (a b : V) : ∃ p, Pair E a b p := by
  have hAx : Axiom fixedPair := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  obtain ⟨p, hp⟩ := hZFC.m fixedPair hAx (fun _ => Classical.choice hZFC.ne) a b
  exact ⟨p, fun x => ⟨(hp x).1, (hp x).2⟩⟩
private theorem ax_union (u : V) :
    ∃ v, ∀ x, E x v ↔ ∃ y, E y u ∧ E x y := by
  have hAx : Axiom fixedUnion := Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  obtain ⟨v, hv⟩ := hZFC.m fixedUnion hAx (fun _ => Classical.choice hZFC.ne) u
  exact ⟨v, fun x => ⟨(hv x).1, (hv x).2⟩⟩
private theorem ax_omega : ∃ w, Omega E w := by
  have hAx : Axiom fixedOmega :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  obtain ⟨w, ⟨⟨z, hz, hzw⟩, hstep⟩, hmin⟩ := hZFC.m fixedOmega hAx (fun _ => Classical.choice hZFC.ne)
  refine ⟨w, ⟨⟨z, hz, hzw⟩, ?_⟩, ?_⟩
  · intro x hxw; obtain ⟨y, hy, hyw⟩ := hstep x hxw; exact ⟨y, fun t => ⟨(hy t).1, (hy t).2⟩, hyw⟩
  · intro a ⟨⟨za, hza, hzaa⟩, hstepa⟩ x hxw
    apply hmin a ⟨⟨za, hza, hzaa⟩, ?_⟩ x hxw
    intro u hua; obtain ⟨y, hy, hya⟩ := hstepa u hua; exact ⟨y, fun t => ⟨(hy t).mp, (hy t).mpr⟩, hya⟩
private theorem ax_foundation {a : V} (hne : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬ E y a := by
  have hAx : Axiom fixedFoundation :=
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
  exact hZFC.m fixedFoundation hAx (fun _ => Classical.choice hZFC.ne) a hne
private theorem ax_sep (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V) (dom : V) :
    ∃ sub, ∀ x, E x sub ↔ E x dom ∧ eval E body (pushValue env x) := by
  have hAx : Axiom (separationSchema n body) := Or.inr (Or.inl ⟨n, body, hB, rfl⟩)
  let s₀ : Nat → V := fun _ => Classical.choice hZFC.ne
  have hSep := eval_allPrefix E n (separationFormula (rename sepIndex body)) s₀
    (mkParams env n) (mkParams_length env n) (hZFC.m (separationSchema n body) hAx s₀)
  obtain ⟨sub, hsub⟩ := hSep dom
  refine ⟨sub, fun x => ?_⟩
  have hEq : eval E (rename sepIndex body)
      (pushValue (pushValue (pushValue (pushParams s₀ (mkParams env n)) dom) sub) x) ↔
      eval E body (pushValue env x) := by
    rw [eval_rename]
    apply eval_congr_bound E body (n + 1) _ _ hB
    intro i hi
    cases i with
    | zero => rfl
    | succ k => exact pushParams_mkParams_lt env s₀ n k (Nat.lt_of_succ_lt_succ hi)
  exact ⟨fun h => let ⟨h1, h2⟩ := (hsub x).1 h; ⟨h1, hEq.mp h2⟩,
         fun ⟨h1, h2⟩ => (hsub x).2 ⟨h1, hEq.mpr h2⟩⟩
private theorem emU {a b : V}
    (ha : Empty E a) (hb : Empty E b) : a = b :=
  ax_ext (fun z hz => False.elim (ha z hz)) (fun z hz => False.elim (hb z hz))
private theorem suU {a b₁ b₂ : V}
    (h1 : Succ E a b₁) (h2 : Succ E a b₂) : b₁ = b₂ :=
  ax_ext (fun z hz => (h2 z).mpr ((h1 z).mp hz)) (fun z hz => (h1 z).mpr ((h2 z).mp hz))
private theorem exists_binUnion (a b : V) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨p, hp⟩ := ax_pair a b
  obtain ⟨u, hu⟩ := ax_union p
  refine ⟨u, fun x => ?_⟩
  rw [hu]
  constructor
  · rintro ⟨y, hyp, hxy⟩; rcases (hp y).mp hyp with rfl | rfl; exact Or.inl hxy; exact Or.inr hxy
  · rintro (hxa | hxb)
    · exact ⟨a, (hp a).mpr (Or.inl rfl), hxa⟩
    · exact ⟨b, (hp b).mpr (Or.inr rfl), hxb⟩
private theorem exists_insert (s x : V) :
    ∃ t, ∀ y, E y t ↔ E y s ∨ y = x := by
  obtain ⟨sx, hsx⟩ := ax_pair x x
  obtain ⟨u, hu⟩ := exists_binUnion s sx
  refine ⟨u, fun y => ?_⟩
  rw [hu]
  exact ⟨fun h => h.elim Or.inl (fun h2 => (hsx y).mp h2 |>.elim Or.inr Or.inr),
         fun h => h.elim Or.inl (fun h2 => Or.inr ((hsx y).mpr (Or.inl h2)))⟩
private theorem exists_succ (a : V) : ∃ b, Succ E a b :=
  exists_insert a a
private theorem exists_orderedPair (a b : V) :
    ∃ p, OrderedPair E a b p := by
  obtain ⟨aa, haa⟩ := ax_pair a a
  obtain ⟨ab, hab⟩ := ax_pair a b
  obtain ⟨p, hp⟩ := ax_pair aa ab
  exact ⟨p, aa, ab, haa, hab, hp⟩
private theorem orderedPair_inj {a b a' b' p : V}
    (h1 : OrderedPair E a b p) (h2 : OrderedPair E a' b' p) : a = a' ∧ b = b' := by
  rcases h1 with ⟨aa, ab, haa, hab, hp1⟩
  rcases h2 with ⟨aa', ab', haa', hab', hp2⟩
  have hmem_aa : aa = aa' ∨ aa = ab' := (hp2 aa).mp ((hp1 aa).mpr (Or.inl rfl))
  have ha_eq : a = a' := by
    rcases hmem_aa with h | h
    · rw [h] at haa; rcases (haa' a).mp ((haa a).mpr (Or.inl rfl)) with rfl | rfl <;> rfl
    · rw [h] at haa; rcases (haa a').mp ((hab' a').mpr (Or.inl rfl)) with rfl | rfl <;> rfl
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  have hmem_ab : ab = aa' ∨ ab = ab' := (hp2 ab).mp ((hp1 ab).mpr (Or.inr rfl))
  rcases hmem_ab with h | h
  · rw [h] at hab
    have hb_eq : b = a := by rcases (haa' b).mp ((hab b).mpr (Or.inr rfl)) with rfl | rfl <;> rfl
    rcases (hp1 ab').mp ((hp2 ab').mpr (Or.inr rfl)) with h' | h'
    · rw [h'] at hab'; have hb' : b' = a := by rcases (haa b').mp ((hab' b').mpr (Or.inr rfl)) with rfl | rfl <;> rfl
      exact hb_eq.trans hb'.symm
    · rw [h', h] at hab'; have hb' : b' = a := by rcases (haa' b').mp ((hab' b').mpr (Or.inr rfl)) with rfl | rfl <;> rfl
      exact hb_eq.trans hb'.symm
  · rw [h] at hab
    rcases (hab' b).mp ((hab b).mpr (Or.inr rfl)) with hba | hbb'
    · by_cases hb'a : b' = a
      · exact hba.trans hb'a.symm
      · rcases (hab b').mp ((hab' b').mpr (Or.inr rfl)) with h1 | h2
        · exact False.elim (hb'a h1)
        · exact h2.symm
    · exact hbb'
private theorem mem_irrefl (x : V) : ¬ E x x := by
  intro hxx
  obtain ⟨s, hs⟩ := ax_pair x x
  obtain ⟨y, hys, hmin⟩ := ax_foundation ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs y).mp hys with rfl | rfl <;> exact hmin y hxx ((hs y).mpr (Or.inl rfl))
private theorem mem_asymm {x y : V} (hxy : E x y) : ¬ E y x := by
  intro hyx
  obtain ⟨s, hs⟩ := ax_pair x y
  obtain ⟨z, hzs, hmin⟩ := ax_foundation ⟨x, (hs x).mpr (Or.inl rfl)⟩
  rcases (hs z).mp hzs with rfl | rfl
  · exact hmin y hyx ((hs y).mpr (Or.inr rfl))
  · exact hmin x hxy ((hs x).mpr (Or.inl rfl))
private theorem omInd (n : Nat) (body : Formula)
    (hB : Bound body (n + 1)) (env : Nat → V)
    (hbase : ∀ z, Empty E z → eval E body (pushValue env z))
    (hstep : ∀ x y, NO E x → Succ E x y →
      eval E body (pushValue env x) → eval E body (pushValue env y)) :
    ∀ x, NO E x → eval E body (pushValue env x) := by
  intro x ⟨w, hw, hxw⟩
  obtain ⟨sub, hsub⟩ := ax_sep n body hB env w
  have hind : Inductive E sub := by
    constructor
    · obtain ⟨z, hz, hzw⟩ := hw.1.1; exact ⟨z, hz, (hsub z).mpr ⟨hzw, hbase z hz⟩⟩
    · intro u husub
      have ⟨huw, hubody⟩ := (hsub u).mp husub
      obtain ⟨y, huy, hyw⟩ := hw.1.2 u huw
      exact ⟨y, huy, (hsub y).mpr ⟨hyw, hstep u y ⟨w, hw, huw⟩ huy hubody⟩⟩
  exact ((hsub x).mp (hw.2 sub hind x hxw)).2
private def fNot (p : Formula) : Formula := .imp p .bot
private def fIff (p q : Formula) : Formula := .and (.imp p q) (.imp q p)
private def fEmpty (a : Nat) : Formula := .all (fNot (.mem 0 (a + 1)))
private def fSucc (a b : Nat) : Formula :=
  .all (fIff (.mem 0 (b + 1)) (.or (.mem 0 (a + 1)) (.eq 0 (a + 1))))
private def fPair (a b p : Nat) : Formula :=
  .all (fIff (.mem 0 (p + 1)) (.or (.eq 0 (a + 1)) (.eq 0 (b + 1))))
private def fOrderedPair (a b p : Nat) : Formula :=
  .ex (.ex (.and (fPair (a + 2) (a + 2) 1) (.and (fPair (a + 2) (b + 2) 0) (fPair 1 0 (p + 2)))))
private def fAt (f x y : Nat) : Formula :=
  .ex (.and (.mem 0 (f + 1)) (fOrderedPair (x + 1) (y + 1) 0))
private def fFunctionOn (f d : Nat) : Formula :=
  .and
    (.all (.imp (.mem 0 (d + 1)) (.ex (.and (fAt (f + 2) 1 0) (.all (.imp (fAt (f + 3) 2 0) (.eq 0 1)))))))
    (.all (.imp (.mem 0 (f + 1)) (.ex (.ex (.and (.mem 1 (d + 3)) (fOrderedPair 1 0 2))))))
private def fInductive (a : Nat) : Formula :=
  .and (.ex (.and (fEmpty 0) (.mem 0 (a + 1))))
    (.all (.imp (.mem 0 (a + 1)) (.ex (.and (fSucc 1 0) (.mem 0 (a + 2))))))
private def fOmega (w : Nat) : Formula :=
  .and (fInductive w) (.all (.imp (fInductive 0) (.all (.imp (.mem 0 (w + 2)) (.mem 0 1)))))
private def fNatObject (x : Nat) : Formula := .ex (.and (fOmega 0) (.mem (x + 1) 0))
private def fNumeral : Nat → Nat → Formula
  | 0, x => fEmpty x
  | k + 1, x => .ex (.and (fNumeral k 0) (fSucc 0 (x + 1)))
private def fAdd (a b c : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject c)
    (.ex (.ex (.ex (.and (fEmpty 2) (.and (fSucc (b + 3) 1) (.and (fFunctionOn 0 1)
      (.and (fAt 0 2 (a + 3)) (.and (fAt 0 (b + 3) (c + 3))
        (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
          (.all (.imp (.mem 0 (b + 4))
            (.ex (.ex (.ex (.and (fSucc 3 2) (.and (fAt 4 3 1) (.and (fAt 4 2 0) (fSucc 1 0))))))))))))))))))))
private def fMul (a b c : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject c)
    (.ex (.ex (.ex (.and (fEmpty 2) (.and (fSucc (b + 3) 1) (.and (fFunctionOn 0 1)
      (.and (fAt 0 2 2) (.and (fAt 0 (b + 3) (c + 3))
        (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
          (.all (.imp (.mem 0 (b + 4))
            (.ex (.ex (.ex (.and (fSucc 3 2) (.and (fAt 4 3 1) (.and (fAt 4 2 0) (fAdd 1 (a + 7) 0))))))))))))))))))))
private def fCantor (a b z : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b) (.and (fNatObject z)
    (.ex (.ex (.ex (.ex (.ex (.ex (.ex
      (.and (fNumeral 2 6) (.and (fAdd (a + 7) (b + 7) 5) (.and (fSucc 5 4)
        (.and (fMul 5 4 3) (.and (fMul 6 (b + 7) 2) (.and (fMul 6 (z + 7) 1)
          (.and (fAdd 3 2 0) (.eq 1 0)))))))))))))))))
private theorem bound_fNot {p : Formula} {n : Nat} (hp : Bound p n) : Bound (fNot p) n := ⟨hp, trivial⟩
private theorem bound_fIff {p q : Formula} {n : Nat} (hp : Bound p n) (hq : Bound q n) : Bound (fIff p q) n := ⟨⟨hp, hq⟩, ⟨hq, hp⟩⟩
private theorem bfE {a n : Nat} (ha : a < n) : Bound (fEmpty a) n := ⟨⟨by omega, by omega⟩, trivial⟩
private theorem bfS {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fSucc a b) n :=
  bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
private theorem bfP {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fPair a b p) n :=
  bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
private theorem bfOP {a b p n : Nat} (ha : a < n) (hb : b < n) (hp : p < n) : Bound (fOrderedPair a b p) n :=
  ⟨bfP (by omega) (by omega) (by omega), ⟨bfP (by omega) (by omega) (by omega), bfP (by omega) (by omega) (by omega)⟩⟩
private theorem bound_fAt {f x y n : Nat} (hf : f < n) (hx : x < n) (hy : y < n) : Bound (fAt f x y) n :=
  ⟨⟨by omega, by omega⟩, bfOP (by omega) (by omega) (by omega)⟩
private theorem bound_fFunctionOn {f d n : Nat} (hf : f < n) (hd : d < n) : Bound (fFunctionOn f d) n :=
  ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩,
   ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, bfOP (by omega) (by omega) (by omega)⟩⟩⟩
private theorem bound_fInductive {a n : Nat} (ha : a < n) : Bound (fInductive a) n :=
  ⟨⟨bfE (by omega), ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
private theorem bound_fOmega {w n : Nat} (hw : w < n) : Bound (fOmega w) n :=
  ⟨bound_fInductive hw, ⟨bound_fInductive (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩
private theorem bfNO {x n : Nat} (hx : x < n) : Bound (fNatObject x) n :=
  ⟨bound_fOmega (by omega), ⟨by omega, by omega⟩⟩
private theorem bound_fNumeral : ∀ {k x n : Nat}, x < n → Bound (fNumeral k x) n
  | 0, _, _, hx => bfE hx
  | k + 1, _, _, hx => ⟨bound_fNumeral (k := k) (by omega), bfS (by omega) (by omega)⟩
private theorem bfA {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fAdd a b c) n :=
  ⟨bfNO ha, ⟨bfNO hb, ⟨bfNO hc,
    ⟨bfE (by omega), ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
        ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
         ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨bound_fAt (by omega) (by omega) (by omega), bfS (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem bfM {a b c n : Nat} (ha : a < n) (hb : b < n) (hc : c < n) : Bound (fMul a b c) n :=
  ⟨bfNO ha, ⟨bfNO hb, ⟨bfNO hc,
    ⟨bfE (by omega), ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
        ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
         ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨bound_fAt (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem bfC {a b z n : Nat} (ha : a < n) (hb : b < n) (hz : z < n) : Bound (fCantor a b z) n :=
  ⟨bfNO ha, ⟨bfNO hb, ⟨bfNO hz,
    ⟨bound_fNumeral (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨bfS (by omega) (by omega),
      ⟨bfM (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fIff (p q : Formula) (s : Nat → V) : eval E (fIff p q) s ↔ (eval E p s ↔ eval E q s) :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun h => ⟨h.mp, h.mpr⟩⟩
private theorem efE (a : Nat) (s : Nat → V) : eval E (fEmpty a) s ↔ Empty E (s a) := Iff.rfl
private theorem efS (a b : Nat) (s : Nat → V) : eval E (fSucc a b) s ↔ Succ E (s a) (s b) :=
  ⟨fun h x => (eval_fIff _ _ _).mp (h x), fun h x => (eval_fIff _ _ _).mpr (h x)⟩
private theorem efP (a b p : Nat) (s : Nat → V) : eval E (fPair a b p) s ↔ Pair E (s a) (s b) (s p) :=
  ⟨fun h x => (eval_fIff _ _ _).mp (h x), fun h x => (eval_fIff _ _ _).mpr (h x)⟩
private theorem efOP (a b p : Nat) (s : Nat → V) : eval E (fOrderedPair a b p) s ↔ OrderedPair E (s a) (s b) (s p) := by
  constructor
  · rintro ⟨aa, ab, h1, h2, h3⟩; exact ⟨aa, ab, (efP _ _ _ _).mp h1, (efP _ _ _ _).mp h2, (efP _ _ _ _).mp h3⟩
  · rintro ⟨aa, ab, h1, h2, h3⟩; exact ⟨aa, ab, (efP _ _ _ _).mpr h1, (efP _ _ _ _).mpr h2, (efP _ _ _ _).mpr h3⟩
private theorem eval_fAt (f x y : Nat) (s : Nat → V) : eval E (fAt f x y) s ↔ At E (s f) (s x) (s y) :=
  ⟨fun ⟨p, h1, h2⟩ => ⟨p, h1, (efOP _ _ _ _).mp h2⟩, fun ⟨p, h1, h2⟩ => ⟨p, h1, (efOP _ _ _ _).mpr h2⟩⟩
private theorem eval_fFunctionOn (f d : Nat) (s : Nat → V) : eval E (fFunctionOn f d) s ↔ FunctionOn E (s f) (s d) := by
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, hu⟩ := h1 x hx; exact ⟨y, (eval_fAt _ _ _ _).mp hy, fun z hz => hu z ((eval_fAt _ _ _ _).mpr hz)⟩
    · obtain ⟨x, y, hx, hp'⟩ := h2 p hp; exact ⟨x, y, hx, (efOP _ _ _ _).mp hp'⟩
  · rintro ⟨h1, h2⟩; refine ⟨fun x hx => ?_, fun p hp => ?_⟩
    · obtain ⟨y, hy, hu⟩ := h1 x hx; exact ⟨y, (eval_fAt _ _ _ _).mpr hy, fun z hz => hu z ((eval_fAt _ _ _ _).mp hz)⟩
    · obtain ⟨x, y, hx, hp'⟩ := h2 p hp; exact ⟨x, y, hx, (efOP _ _ _ _).mpr hp'⟩
private theorem eval_fInductive (a : Nat) (s : Nat → V) : eval E (fInductive a) s ↔ Inductive E (s a) := by
  constructor
  · rintro ⟨⟨z, hz, hza⟩, hs⟩; exact ⟨⟨z, hz, hza⟩, fun x hx => let ⟨y, h1, h2⟩ := hs x hx; ⟨y, (efS _ _ _).mp h1, h2⟩⟩
  · rintro ⟨⟨z, hz, hza⟩, hs⟩; exact ⟨⟨z, hz, hza⟩, fun x hx => let ⟨y, h1, h2⟩ := hs x hx; ⟨y, (efS _ _ _).mpr h1, h2⟩⟩
private theorem eval_fOmega (w : Nat) (s : Nat → V) : eval E (fOmega w) s ↔ Omega E (s w) :=
  ⟨fun ⟨h1, h2⟩ => ⟨(eval_fInductive _ _).mp h1, fun a ha x hx => h2 a ((eval_fInductive _ _).mpr ha) x hx⟩,
   fun ⟨h1, h2⟩ => ⟨(eval_fInductive _ _).mpr h1, fun a ha x hx => h2 a ((eval_fInductive _ _).mp ha) x hx⟩⟩
private theorem efNO (x : Nat) (s : Nat → V) : eval E (fNatObject x) s ↔ NO E (s x) :=
  ⟨fun ⟨w, h1, h2⟩ => ⟨w, (eval_fOmega _ _).mp h1, h2⟩, fun ⟨w, h1, h2⟩ => ⟨w, (eval_fOmega _ _).mpr h1, h2⟩⟩
private theorem efN : ∀ (k x : Nat) (s : Nat → V), eval E (fNumeral k x) s ↔ Numeral E k (s x)
  | 0, _, _ => Iff.rfl
  | k + 1, _, _ =>
    ⟨fun ⟨y, h1, h2⟩ => ⟨y, (efN k 0 _).mp h1, (efS _ _ _).mp h2⟩,
     fun ⟨y, h1, h2⟩ => ⟨y, (efN k 0 _).mpr h1, (efS _ _ _).mpr h2⟩⟩
private theorem efA (a b c : Nat) (s : Nat → V) : eval E (fAdd a b c) s ↔ Add E (s a) (s b) (s c) := by
  constructor
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mp ha, (efNO _ _).mp hb, (efNO _ _).mp hc,
      z, dom, f, hz, (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfb,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2, (eval_fAt _ _ _ _).mp h3, (efS _ _ _).mp h4⟩
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb, (efNO _ _).mpr hc,
      z, dom, f, hz, (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfb,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2, (eval_fAt _ _ _ _).mpr h3, (efS _ _ _).mpr h4⟩
private theorem efM (a b c : Nat) (s : Nat → V) : eval E (fMul a b c) s ↔ Mul E (s a) (s b) (s c) := by
  constructor
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mp ha, (efNO _ _).mp hb, (efNO _ _).mp hc,
      z, dom, f, hz, (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfb,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2, (eval_fAt _ _ _ _).mp h3, (efA _ _ _ _).mp h4⟩
  · rintro ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
    refine ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb, (efNO _ _).mpr hc,
      z, dom, f, hz, (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfb,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2, (eval_fAt _ _ _ _).mpr h3, (efA _ _ _ _).mpr h4⟩
private theorem efC (a b z : Nat) (s : Nat → V) : eval E (fCantor a b z) s ↔ Cantor E (s a) (s b) (s z) := by
  constructor
  · rintro ⟨ha, hb, hz, two, sum, next, prod, tb, tz, tot, h2, hadd, hs, hm1, hm2, hm3, ha2, heq⟩
    exact ⟨(efNO _ _).mp ha, (efNO _ _).mp hb, (efNO _ _).mp hz,
      two, sum, next, prod, tb, tz, tot, (efN 2 _ _).mp h2, (efA _ _ _ _).mp hadd,
      (efS _ _ _).mp hs, (efM _ _ _ _).mp hm1, (efM _ _ _ _).mp hm2,
      (efM _ _ _ _).mp hm3, (efA _ _ _ _).mp ha2, heq⟩
  · rintro ⟨ha, hb, hz, two, sum, next, prod, tb, tz, tot, h2, hadd, hs, hm1, hm2, hm3, ha2, heq⟩
    exact ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb, (efNO _ _).mpr hz,
      two, sum, next, prod, tb, tz, tot, (efN 2 _ _).mpr h2, (efA _ _ _ _).mpr hadd,
      (efS _ _ _).mpr hs, (efM _ _ _ _).mpr hm1, (efM _ _ _ _).mpr hm2,
      (efM _ _ _ _).mpr hm3, (efA _ _ _ _).mpr ha2, heq⟩
private theorem nZer {z : V} (hz : Empty E z) : NO E z := by
  obtain ⟨w, hw⟩ := (ax_omega (V := V)); obtain ⟨z', hz', hz'w⟩ := hw.1.1
  rw [emU hz hz']; exact ⟨w, hw, hz'w⟩
private theorem nSuc {x y : V}
    (hx : NO E x) (hxy : Succ E x y) : NO E y := by
  rcases hx with ⟨w, hw, hxw⟩; obtain ⟨y', huy', hy'w⟩ := hw.1.2 x hxw
  rw [suU hxy huy']; exact ⟨w, hw, hy'w⟩
private theorem nat_lt_trans :
    ∀ z, NO E z → ∀ x y, E x y → E y z → E x z := by
  let body : Formula := .all (.all (.imp (.mem 1 0) (.imp (.mem 0 2) (.mem 1 2))))
  exact omInd 0 body
    ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩
    (fun _ => Classical.choice hZFC.ne)
    (fun z hz _ y _ hyz => False.elim (hz y hyz))
    (fun _ _ _ hzz' ih x y hxy hyz' => by
      rcases (hzz' y).mp hyz' with hyz | rfl
      · exact (hzz' x).mpr (Or.inl (ih x y hxy hyz))
      · exact (hzz' x).mpr (Or.inl hxy))
private theorem nat_zero_le {z : V} (hz : Empty E z) :
    ∀ x, NO E x → z = x ∨ E z x := by
  let body : Formula := .or (.eq 1 0) (.mem 1 0)
  exact omInd 1 body ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩ (fun _ => z)
    (fun z' hz' => Or.inl (emU hz hz'))
    (fun _ _ _ hxy ih => by
      dsimp only [body, eval, pushValue] at ih ⊢
      rcases ih with hzx | hzx
      · exact Or.inr ((hxy z).mpr (Or.inr hzx))
      · exact Or.inr ((hxy z).mpr (Or.inl hzx)))
private theorem nat_succ_le_iff {x x' : V}
    (_hx : NO E x) (hxx' : Succ E x x') :
    ∀ y, NO E y → (E x y ↔ x' = y ∨ E x' y) := by
  let body : Formula := fIff (.mem 1 0) (.or (.eq 2 0) (.mem 2 0))
  let env : Nat → V := fun i => if i = 0 then x else x'
  have h := omInd 2 body
    (bound_fIff ⟨by omega, by omega⟩ ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩) env
    (fun z hz => (eval_fIff _ _ _).mpr ⟨fun hxz => False.elim (hz x hxz), fun h => by
      dsimp only [eval, pushValue, env] at h
      rcases h with heq | hx'z
      · exact False.elim (hz x (heq ▸ (hxx' x).mpr (Or.inr rfl)))
      · exact False.elim (hz x' hx'z)⟩)
    (fun _ _ _ hyy' ih => by
      have ih' := (eval_fIff _ _ _).mp ih
      apply (eval_fIff _ _ _).mpr
      dsimp only [eval, pushValue, env] at ih' ⊢
      constructor
      · intro hxy'
        rcases (hyy' x).mp hxy' with hxy | hxy
        · rcases ih'.mp hxy with heq | hx'y
          · exact Or.inr ((hyy' x').mpr (Or.inr heq))
          · exact Or.inr ((hyy' x').mpr (Or.inl hx'y))
        · exact Or.inl (suU hxx' (hxy ▸ hyy'))
      · rintro (heq | hx'y')
        · exact heq ▸ (hxx' x).mpr (Or.inr rfl)
        · rcases (hyy' x').mp hx'y' with hx'y | heq
          · exact (hyy' x).mpr (Or.inl (ih'.mpr (Or.inr hx'y)))
          · exact (hyy' x).mpr (Or.inl (ih'.mpr (Or.inl heq))))
  intro y hy; exact (eval_fIff _ _ _).mp (h y hy)
private theorem nTri :
    ∀ x, NO E x → ∀ y, NO E y → E x y ∨ x = y ∨ E y x := by
  intro x hx
  let body : Formula := .or (.mem 1 0) (.or (.eq 1 0) (.mem 0 1))
  exact omInd 1 body ⟨⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩ (fun _ => x)
    (fun z hz => by
      dsimp only [body, eval, pushValue]
      rcases nat_zero_le hz x hx with hzx | hzx
      · exact Or.inr (Or.inl hzx.symm)
      · exact Or.inr (Or.inr hzx))
    (fun y _ hy hyy' ih => by
      dsimp only [body, eval, pushValue] at ih ⊢
      rcases ih with hxy | hxy | hyx
      · exact Or.inl ((hyy' x).mpr (Or.inl hxy))
      · exact Or.inl ((hyy' x).mpr (Or.inr hxy))
      · rcases (nat_succ_le_iff hy hyy' x hx).mp hyx with hy'x | hy'x
        · exact Or.inr (Or.inl hy'x.symm)
        · exact Or.inr (Or.inr hy'x))
private theorem nCas :
    ∀ x, NO E x → Empty E x ∨ ∃ p, NO E p ∧ Succ E p x := by
  let body : Formula := .or (fEmpty 0) (.ex (.and (fNatObject 0) (fSucc 0 1)))
  have h := omInd 0 body
    ⟨bfE (by omega), ⟨bfNO (by omega), bfS (by omega) (by omega)⟩⟩
    (fun _ => Classical.choice hZFC.ne)
    (fun _ hz => Or.inl hz)
    (fun x _ hx hxy _ => Or.inr ⟨x, (efNO _ _).mpr hx, (efS _ _ _).mpr hxy⟩)
  intro x hx
  rcases h x hx with hz | ⟨p, hp, hpx⟩
  · exact Or.inl hz
  · exact Or.inr ⟨p, (efNO _ _).mp hp, (efS _ _ _).mp hpx⟩
private theorem functionOn_singleton {z dom a : V}
    (hz : Empty E z) (hdom : Succ E z dom) :
    ∃ f, FunctionOn E f dom ∧ At E f z a ∧ ∀ x y, At E f x y → x = z ∧ y = a := by
  obtain ⟨p, hp⟩ := exists_orderedPair z a
  obtain ⟨f, hf⟩ := ax_pair p p
  have hAt : ∀ x y, At E f x y ↔ x = z ∧ y = a := fun x y =>
    ⟨fun ⟨q, hqf, hq⟩ => by rcases (hf q).mp hqf with rfl | rfl <;> exact orderedPair_inj hq hp,
     fun ⟨rfl, rfl⟩ => ⟨p, (hf p).mpr (Or.inl rfl), hp⟩⟩
  refine ⟨f, ⟨fun x hx => ?_, fun q hq => ?_⟩, (hAt z a).mpr ⟨rfl, rfl⟩, fun x y h => (hAt x y).mp h⟩
  · rcases (hdom x).mp hx with hxz | rfl
    · exact False.elim (hz x hxz)
    · exact ⟨a, (hAt x a).mpr ⟨rfl, rfl⟩, fun w hw => ((hAt x w).mp hw).2⟩
  · rcases (hf q).mp hq with rfl | rfl <;> exact ⟨z, a, (hdom z).mpr (Or.inr rfl), hp⟩
private theorem functionOn_extend {f dom dom' y : V}
    (hfun : FunctionOn E f dom) (hdom' : Succ E dom dom') :
    ∃ f', FunctionOn E f' dom' ∧ (∀ x w, At E f' x w ↔ At E f x w ∨ (x = dom ∧ w = y)) := by
  obtain ⟨p, hp⟩ := exists_orderedPair dom y
  obtain ⟨f', hf'⟩ := exists_insert f p
  have hAt : ∀ x w, At E f' x w ↔ At E f x w ∨ (x = dom ∧ w = y) := fun x w =>
    ⟨fun ⟨q, hqf', hq⟩ => by
      rcases (hf' q).mp hqf' with hqf | rfl
      · exact Or.inl ⟨q, hqf, hq⟩
      · exact Or.inr (orderedPair_inj hq hp),
     fun h => h.elim (fun ⟨q, hqf, hq⟩ => ⟨q, (hf' q).mpr (Or.inl hqf), hq⟩)
       (fun ⟨rfl, rfl⟩ => ⟨p, (hf' p).mpr (Or.inr rfl), hp⟩)⟩
  refine ⟨f', ⟨fun x hx => ?_, fun q hq => ?_⟩, hAt⟩
  · rcases (hdom' x).mp hx with hxdom | rfl
    · obtain ⟨w, hfw, huniq⟩ := hfun.1 x hxdom
      refine ⟨w, (hAt x w).mpr (Or.inl hfw), fun z hz => ?_⟩
      rcases (hAt x z).mp hz with hfz | ⟨hxd, _⟩
      · exact huniq z hfz
      · exact False.elim (mem_irrefl x (hxd ▸ hxdom))
    · refine ⟨y, (hAt x y).mpr (Or.inr ⟨rfl, rfl⟩), fun z hz => ?_⟩
      rcases (hAt x z).mp hz with ⟨q, hqf, hq⟩ | ⟨_, hzy⟩
      · obtain ⟨u, _, hudom, huv⟩ := hfun.2 q hqf
        exact False.elim (mem_irrefl x ((orderedPair_inj hq huv).1 ▸ hudom))
      · exact hzy
  · rcases (hf' q).mp hq with hqf | rfl
    · obtain ⟨u, v, hudom, huv⟩ := hfun.2 q hqf; exact ⟨u, v, (hdom' u).mpr (Or.inl hudom), huv⟩
    · exact ⟨dom, y, (hdom' dom).mpr (Or.inr rfl), hp⟩
private theorem functionOn_at_unique {f dom x y₁ y₂ : V} (hfun : FunctionOn E f dom)
    (hx : E x dom) (h1 : At E f x y₁) (h2 : At E f x y₂) : y₁ = y₂ := by
  obtain ⟨y, _, hu⟩ := hfun.1 x hx
  exact (hu y₁ h1).trans (hu y₂ h2).symm
private theorem adZ {a z : V}
    (ha : NO E a) (hz : Empty E z) : Add E a z a := by
  have hzNat := nZer hz
  obtain ⟨dom, hdom⟩ := exists_succ z
  obtain ⟨f, hfun, hfza, hfat⟩ := functionOn_singleton hz hdom
  exact ⟨ha, hzNat, ha, z, dom, f, hz, hdom, hfun, hfza, hfza,
    fun i x _ h => (hfat i x h).2 ▸ ha, fun i hi => False.elim (hz i hi)⟩
private theorem adS {a b b' c c' : V}
    (habc : Add E a b c) (hbb' : Succ E b b') (hcc' : Succ E c c') : Add E a b' c' := by
  rcases habc with ⟨ha, hb, hc, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
  have hb' := nSuc hb hbb'; have hc' := nSuc hc hcc'
  have := suU hdom hbb'; subst this
  obtain ⟨dom', hdom'⟩ := exists_succ dom
  obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hfun hdom'
  refine ⟨ha, hb', hc', z, dom', f', hz, hdom', hfun',
    (hf'at z a).mpr (Or.inl hf0), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), fun i x _ hfix => ?_, fun i hi => ?_⟩
  · rcases (hf'at i x).mp hfix with ⟨q, hqf, hq⟩ | ⟨_, rfl⟩
    · obtain ⟨u, v, hud, huv⟩ := hfun.2 q hqf; rw [(orderedPair_inj hq huv).2]; exact hnat u v hud ⟨q, hqf, huv⟩
    · exact hc'
  · rcases (hbb' i).mp hi with hib | rfl
    · obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hib
      exact ⟨j, x, y, h1, (hf'at i x).mpr (Or.inl h2), (hf'at j y).mpr (Or.inl h3), h4⟩
    · exact ⟨dom, c, c', hbb', (hf'at i c).mpr (Or.inl hfb), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), hcc'⟩
private theorem add_exists {a : V} (ha : NO E a) :
    ∀ b, NO E b → ∃ c, Add E a b c := by
  let body : Formula := .ex (fAdd 2 1 0)
  have h := omInd 1 body (bfA (by omega) (by omega) (by omega)) (fun _ => a)
    (fun z hz => ⟨a, (efA _ _ _ _).mpr (adZ ha hz)⟩)
    (fun b _ _ hbb' ⟨c, hc⟩ => by
      have habc : Add E a b c := (efA _ _ _ _).mp hc
      obtain ⟨c', hcc'⟩ := exists_succ c
      exact ⟨c', (efA _ _ _ _).mpr (adS habc hbb' hcc')⟩)
  intro b hb; obtain ⟨c, hc⟩ := h b hb; exact ⟨c, (efA _ _ _ _).mp hc⟩
private theorem adU {a b c₁ c₂ : V}
    (h1 : Add E a b c₁) (h2 : Add E a b c₂) : c₁ = c₂ := by
  rcases h1 with ⟨_, hb, _, z1, dom1, f1, hz1, hdom1, hfun1, hf10, hf1b, _, hstep1⟩
  rcases h2 with ⟨_, _, _, z2, dom2, f2, hz2, hdom2, hfun2, hf20, hf2b, _, hstep2⟩
  have := emU hz1 hz2; subst this
  have := suU hdom1 hdom2; subst this
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  let env : Nat → V := fun k => if k = 0 then dom1 else if k = 1 then f1 else f2
  have hAgree := omInd 3 body
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩ env
    (fun z hz _ x y hx hy => by
      have := emU hz hz1; subst this
      have hzd : E z dom1 := (hdom1 z).mpr (by rcases nat_zero_le hz b hb with rfl | h; exact Or.inr rfl; exact Or.inl h)
      exact (functionOn_at_unique hfun1 hzd ((eval_fAt _ _ _ _).mp hx) hf10).trans
        (functionOn_at_unique hfun2 hzd ((eval_fAt _ _ _ _).mp hy) hf20).symm)
    (fun i j _ hij ih hjd x y hx hy => by
      have hib : E i b := by
        rcases (hdom1 j).mp hjd with hjb | rfl
        · exact nat_lt_trans b hb i j ((hij i).mpr (Or.inr rfl)) hjb
        · exact (hij i).mpr (Or.inr rfl)
      obtain ⟨j1, x1, y1, hij1, hf1i, hf1j, hxy1⟩ := hstep1 i hib
      obtain ⟨j2, x2, y2, hij2, hf2i, hf2j, hxy2⟩ := hstep2 i hib
      have := suU hij1 hij; subst this
      have := suU hij2 hij; subst this
      have hid : E i dom1 := (hdom1 i).mpr (Or.inl hib)
      have hx12 : x1 = x2 := ih hid x1 x2 ((eval_fAt _ _ _ _).mpr hf1i) ((eval_fAt _ _ _ _).mpr hf2i)
      subst hx12
      have hy12 : y1 = y2 := suU hxy1 hxy2
      exact (functionOn_at_unique hfun1 hjd ((eval_fAt _ _ _ _).mp hx) hf1j).trans
        (hy12.trans (functionOn_at_unique hfun2 hjd ((eval_fAt _ _ _ _).mp hy) hf2j).symm))
  exact hAgree b hb ((hdom1 b).mpr (Or.inr rfl)) c₁ c₂ ((eval_fAt _ _ _ _).mpr hf1b) ((eval_fAt _ _ _ _).mpr hf2b)
private theorem muZ {a z : V}
    (ha : NO E a) (hz : Empty E z) : Mul E a z z := by
  have hzNat := nZer hz
  obtain ⟨dom, hdom⟩ := exists_succ z
  obtain ⟨f, hfun, hfzz, hfat⟩ := functionOn_singleton hz hdom
  exact ⟨ha, hzNat, hzNat, z, dom, f, hz, hdom, hfun, hfzz, hfzz,
    fun i x _ h => (hfat i x h).2 ▸ hzNat, fun i hi => False.elim (hz i hi)⟩
private theorem muS {a b b' c c' : V}
    (habc : Mul E a b c) (hbb' : Succ E b b') (hadd : Add E c a c') : Mul E a b' c' := by
  rcases habc with ⟨ha, hb, _, z, dom, f, hz, hdom, hfun, hf0, hfb, hnat, hstep⟩
  have hb' := nSuc hb hbb'; have hc' := hadd.2.2.1
  have := suU hdom hbb'; subst this
  obtain ⟨dom', hdom'⟩ := exists_succ dom
  obtain ⟨f', hfun', hf'at⟩ := functionOn_extend hfun hdom'
  refine ⟨ha, hb', hc', z, dom', f', hz, hdom', hfun',
    (hf'at z z).mpr (Or.inl hf0), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), fun i x _ hfix => ?_, fun i hi => ?_⟩
  · rcases (hf'at i x).mp hfix with ⟨q, hqf, hq⟩ | ⟨_, rfl⟩
    · obtain ⟨u, v, hud, huv⟩ := hfun.2 q hqf; rw [(orderedPair_inj hq huv).2]; exact hnat u v hud ⟨q, hqf, huv⟩
    · exact hc'
  · rcases (hbb' i).mp hi with hib | rfl
    · obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hib
      exact ⟨j, x, y, h1, (hf'at i x).mpr (Or.inl h2), (hf'at j y).mpr (Or.inl h3), h4⟩
    · exact ⟨dom, c, c', hbb', (hf'at i c).mpr (Or.inl hfb), (hf'at dom c').mpr (Or.inr ⟨rfl, rfl⟩), hadd⟩
private theorem mul_exists {a : V} (ha : NO E a) :
    ∀ b, NO E b → ∃ c, Mul E a b c := by
  let body : Formula := .ex (fMul 2 1 0)
  have h := omInd 1 body (bfM (by omega) (by omega) (by omega)) (fun _ => a)
    (fun z hz => ⟨z, (efM _ _ _ _).mpr (muZ ha hz)⟩)
    (fun b _ _ hbb' ⟨c, hc⟩ => by
      have hm : Mul E a b c := (efM _ _ _ _).mp hc
      obtain ⟨c', hadd⟩ := add_exists hm.2.2.1 a ha
      exact ⟨c', (efM _ _ _ _).mpr (muS hm hbb' hadd)⟩)
  intro b hb; obtain ⟨c, hc⟩ := h b hb; exact ⟨c, (efM _ _ _ _).mp hc⟩
private theorem muU {a b c₁ c₂ : V}
    (h1 : Mul E a b c₁) (h2 : Mul E a b c₂) : c₁ = c₂ := by
  rcases h1 with ⟨_, hb, _, z1, dom1, f1, hz1, hdom1, hfun1, hf10, hf1b, _, hstep1⟩
  rcases h2 with ⟨_, _, _, z2, dom2, f2, hz2, hdom2, hfun2, hf20, hf2b, _, hstep2⟩
  have := emU hz1 hz2; subst this
  have := suU hdom1 hdom2; subst this
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 4 2 1) (.imp (fAt 5 2 0) (.eq 1 0)))))
  let env : Nat → V := fun k => if k = 0 then dom1 else if k = 1 then f1 else f2
  have hAgree := omInd 3 body
    ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩ env
    (fun z hz _ x y hx hy => by
      have := emU hz hz1; subst this
      have hzd : E z dom1 := (hdom1 z).mpr (by rcases nat_zero_le hz b hb with rfl | h; exact Or.inr rfl; exact Or.inl h)
      exact (functionOn_at_unique hfun1 hzd ((eval_fAt _ _ _ _).mp hx) hf10).trans
        (functionOn_at_unique hfun2 hzd ((eval_fAt _ _ _ _).mp hy) hf20).symm)
    (fun i j _ hij ih hjd x y hx hy => by
      have hib : E i b := by
        rcases (hdom1 j).mp hjd with hjb | rfl
        · exact nat_lt_trans b hb i j ((hij i).mpr (Or.inr rfl)) hjb
        · exact (hij i).mpr (Or.inr rfl)
      obtain ⟨j1, x1, y1, hij1, hf1i, hf1j, hxy1⟩ := hstep1 i hib
      obtain ⟨j2, x2, y2, hij2, hf2i, hf2j, hxy2⟩ := hstep2 i hib
      have := suU hij1 hij; subst this
      have := suU hij2 hij; subst this
      have hid : E i dom1 := (hdom1 i).mpr (Or.inl hib)
      have hx12 : x1 = x2 := ih hid x1 x2 ((eval_fAt _ _ _ _).mpr hf1i) ((eval_fAt _ _ _ _).mpr hf2i)
      subst hx12
      have hy12 : y1 = y2 := adU hxy1 hxy2
      exact (functionOn_at_unique hfun1 hjd ((eval_fAt _ _ _ _).mp hx) hf1j).trans
        (hy12.trans (functionOn_at_unique hfun2 hjd ((eval_fAt _ _ _ _).mp hy) hf2j).symm))
  exact hAgree b hb ((hdom1 b).mpr (Or.inr rfl)) c₁ c₂ ((eval_fAt _ _ _ _).mpr hf1b) ((eval_fAt _ _ _ _).mpr hf2b)
private noncomputable def zV : V := Classical.choose ((ax_empty (V := V)))
private theorem zE : Empty E (zV) := Classical.choose_spec ((ax_empty (V := V)))
private theorem zN : NO E (zV) := nZer (zE)
private noncomputable def sV (a : V) : V := Classical.choose (exists_succ a)
private theorem sVS (a : V) : Succ E a (sV a) := Classical.choose_spec (exists_succ a)
private theorem sVN {a : V} (ha : NO E a) : NO E (sV a) :=
  nSuc ha (sVS a)
private noncomputable def nV : Nat → V
  | 0 => zV
  | k + 1 => sV (nV k)
private theorem nVnm : ∀ k, Numeral E k (nV k)
  | 0 => zE
  | k + 1 => ⟨nV k, nVnm k, sVS _⟩
private theorem nVN : ∀ k, NO E (nV k)
  | 0 => zN
  | k + 1 => sVN (nVN k)
private theorem nmU : ∀ {k x y}, Numeral E k x → Numeral E k y → x = y
  | 0, _, _, hx, hy => emU hx hy
  | k + 1, _, _, ⟨x', hx', hsx⟩, ⟨y', hy', hsy⟩ => by
    rw [nmU hx' hy'] at hsx; exact suU hsx hsy
open Classical in
private noncomputable def aV (a b : V) : V :=
  if h : NO E a ∧ NO E b then Classical.choose (add_exists h.1 b h.2) else zV
private theorem aVS {a b : V} (ha : NO E a) (hb : NO E b) :
    Add E a b (aV a b) := by
  classical
  unfold aV; rw [dif_pos ⟨ha, hb⟩]; exact Classical.choose_spec (add_exists ha b hb)
private theorem aVN {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (aV a b) := (aVS ha hb).2.2.1
private theorem aIff {a b c : V} (ha : NO E a) (hb : NO E b) :
    Add E a b c ↔ c = aV a b :=
  ⟨fun h => adU h (aVS ha hb), fun h => h ▸ aVS ha hb⟩
private theorem aVz {a : V} (ha : NO E a) :
    aV a (zV) = a :=
  adU (aVS ha (zN)) (adZ ha (zE))
private theorem aVs {a b : V} (ha : NO E a) (hb : NO E b) :
    aV a (sV b) = sV (aV a b) :=
  adU (aVS ha (sVN hb))
    (adS (aVS ha hb) (sVS b) (sVS _))
open Classical in
private noncomputable def mV (a b : V) : V :=
  if h : NO E a ∧ NO E b then Classical.choose (mul_exists h.1 b h.2) else zV
private theorem mVS {a b : V} (ha : NO E a) (hb : NO E b) :
    Mul E a b (mV a b) := by
  classical
  unfold mV; rw [dif_pos ⟨ha, hb⟩]; exact Classical.choose_spec (mul_exists ha b hb)
private theorem mVN {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (mV a b) := (mVS ha hb).2.2.1
private theorem mIff {a b c : V} (ha : NO E a) (hb : NO E b) :
    Mul E a b c ↔ c = mV a b :=
  ⟨fun h => muU h (mVS ha hb), fun h => h ▸ mVS ha hb⟩
private theorem mVz {a : V} (ha : NO E a) :
    mV a (zV) = zV :=
  muU (mVS ha (zN)) (muZ ha (zE))
private theorem mVs {a b : V} (ha : NO E a) (hb : NO E b) :
    mV a (sV b) = aV (mV a b) a :=
  muU (mVS ha (sVN hb))
    (muS (mVS ha hb) (sVS b) (aVS (mVN ha hb) ha))
private theorem addV_numV (a : Nat) :
    ∀ b, aV (nV a : V) (nV b : V) = nV (a + b)
  | 0 => aVz (nVN a)
  | b + 1 => by
    rw [show nV (b + 1) = sV (nV b) from rfl,
      aVs (nVN a) (nVN b), addV_numV a b]; rfl
private theorem addV_le_left {a : V} (ha : NO E a) :
    ∀ b, NO E b → (a = aV a b ∨ E a (aV a b)) := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (.or (.eq 2 0) (.mem 2 0)))
  have h := omInd 1 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩ (fun _ => a)
    (fun z hz => ⟨a, (efA _ _ _ _).mpr (adZ ha hz), Or.inl rfl⟩)
    (fun b _ _ hbb' ⟨c, hc, hle⟩ => by
      have habc : Add E a b c := (efA _ _ _ _).mp hc
      obtain ⟨c', hcc'⟩ := exists_succ c
      refine ⟨c', (efA _ _ _ _).mpr (adS habc hbb' hcc'), Or.inr ?_⟩
      dsimp only [eval, pushValue] at hle ⊢
      rcases hle with rfl | hac
      · exact (hcc' a).mpr (Or.inr rfl)
      · exact (hcc' a).mpr (Or.inl hac))
  intro b hb
  obtain ⟨c, hc, hle⟩ := h b hb
  have heq : c = aV a b := (aIff ha hb).mp ((efA _ _ _ _).mp hc)
  dsimp only [eval, pushValue] at hle; rwa [← heq]
private theorem zaV :
    ∀ a, NO E a → aV (zV) a = a := by
  let body : Formula := fAdd 1 0 0
  have h := omInd 1 body (bfA (by omega) (by omega) (by omega)) (fun _ => (zV : V))
    (fun z hz => by
      rw [emU hz (zE)]
      exact (efA _ _ _ _).mpr (adZ (zN) (zE)))
    (fun x _ _ hxy ih => by
      have h1 : Add E (zV) x x := (efA _ _ _ _).mp ih
      exact (efA _ _ _ _).mpr (adS h1 hxy hxy))
  intro a ha; exact ((aIff (zN) ha).mp ((efA _ _ _ _).mp (h a ha))).symm
private theorem saV {a : V} (ha : NO E a) :
    ∀ b, NO E b → aV (sV a) b = sV (aV a b) := by
  let body : Formula := .ex (.ex (.and (fAdd 3 2 1) (.and (fSucc 1 0) (fAdd 4 2 0))))
  let env : Nat → V := fun i => if i = 0 then a else sV a
  have h := omInd 2 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨bfS (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩ env
    (fun z hz => ⟨a, sV a, (efA _ _ _ _).mpr (adZ ha hz),
      (efS _ _ _).mpr (sVS a),
      (efA _ _ _ _).mpr (adZ (sVN ha) hz)⟩)
    (fun b _ _ hbb' ⟨c, c', h1, h2, h3⟩ => by
      have h1' : Add E a b c := (efA _ _ _ _).mp h1
      have h2' : Succ E c c' := (efS _ _ _).mp h2
      have h3' : Add E (sV a) b c' := (efA _ _ _ _).mp h3
      obtain ⟨c'', hc''⟩ := exists_succ c'
      exact ⟨c', c'', (efA _ _ _ _).mpr (adS h1' hbb' h2'),
        (efS _ _ _).mpr hc'', (efA _ _ _ _).mpr (adS h3' hbb' hc'')⟩)
  intro b hb
  obtain ⟨c, c', h1, h2, h3⟩ := h b hb
  have hc : c = aV a b := (aIff ha hb).mp ((efA _ _ _ _).mp h1)
  have hc' : c' = sV c := suU ((efS _ _ _).mp h2) (sVS c)
  have h3' : c' = aV (sV a) b := (aIff (sVN ha) hb).mp ((efA _ _ _ _).mp h3)
  rw [← h3', hc', hc]
private theorem aVc {a : V} (ha : NO E a) :
    ∀ b, NO E b → aV a b = aV b a := by
  let body : Formula := .ex (.and (fAdd 2 1 0) (fAdd 1 2 0))
  have h := omInd 1 body ⟨bfA (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩ (fun _ => a)
    (fun z hz => by
      have hzeq : z = zV := emU hz (zE)
      refine ⟨a, (efA _ _ _ _).mpr (adZ ha hz), (efA _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]; rw [hzeq]
      have hspec := aVS (zN) ha
      rwa [zaV a ha] at hspec)
    (fun b b' hb hbb' ⟨c, h1, h2⟩ => by
      have hb' := suU hbb' (sVS b); subst hb'
      have h1' : Add E a b c := (efA _ _ _ _).mp h1
      have h2' : Add E b a c := (efA _ _ _ _).mp h2
      have hc2 : c = aV b a := (aIff hb ha).mp h2'
      refine ⟨sV c, (efA _ _ _ _).mpr (adS h1' hbb' (sVS c)),
        (efA _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]
      have hss := saV hb a ha
      rw [← hc2] at hss; rw [← hss]; exact aVS (sVN hb) ha)
  intro b hb
  obtain ⟨c, h1, h2⟩ := h b hb
  exact ((aIff ha hb).mp ((efA _ _ _ _).mp h1)).symm.trans
    ((aIff hb ha).mp ((efA _ _ _ _).mp h2))
private theorem aVa {a b : V} (ha : NO E a) (hb : NO E b) :
    ∀ c, NO E c → aV (aV a b) c = aV a (aV b c) := by
  let body : Formula := .ex (.ex (.and (fAdd 4 2 1) (.and (fAdd 3 1 0) (fAdd 5 2 0))))
  let env : Nat → V := fun i => if i = 0 then a else if i = 1 then b else aV a b
  have h := omInd 3 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩ env
    (fun z hz => ⟨b, aV a b, (efA _ _ _ _).mpr (adZ hb hz),
      (efA _ _ _ _).mpr (aVS ha hb),
      (efA _ _ _ _).mpr (adZ (aVN ha hb) hz)⟩)
    (fun c _ _ hcc' ⟨bc, abc, h1, h2, h3⟩ => by
      have h1' : Add E b c bc := (efA _ _ _ _).mp h1
      have h2' : Add E a bc abc := (efA _ _ _ _).mp h2
      have h3' : Add E (aV a b) c abc := (efA _ _ _ _).mp h3
      obtain ⟨bc', hbc'⟩ := exists_succ bc
      obtain ⟨abc', habc'⟩ := exists_succ abc
      exact ⟨bc', abc', (efA _ _ _ _).mpr (adS h1' hcc' hbc'),
        (efA _ _ _ _).mpr (adS h2' hbc' habc'),
        (efA _ _ _ _).mpr (adS h3' hcc' habc')⟩)
  intro c hc
  obtain ⟨bc, abc, h1, h2, h3⟩ := h c hc
  have hbc : bc = aV b c := (aIff hb hc).mp ((efA _ _ _ _).mp h1)
  have h2' : abc = aV a bc := (aIff ha (hbc ▸ aVN hb hc)).mp ((efA _ _ _ _).mp h2)
  have h3' : abc = aV (aV a b) c := (aIff (aVN ha hb) hc).mp ((efA _ _ _ _).mp h3)
  rw [← h3', h2', hbc]
private theorem addV_lt_addV_left {a : V} (ha : NO E a) :
    ∀ c, NO E c → ∀ b, NO E b → E b c → E (aV a b) (aV a c) := by
  let body : Formula := .all (.imp (fNatObject 0) (.imp (.mem 0 1)
    (.ex (.ex (.and (fAdd 4 2 1) (.and (fAdd 4 3 0) (.mem 1 0)))))))
  have h := omInd 1 body
    ⟨bfNO (by omega), ⟨⟨by omega, by omega⟩,
      ⟨bfA (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩⟩ (fun _ => a)
    (fun z hz _ _ hbz => False.elim (hz _ hbz))
    (fun c c' hc hcc' ih b hb0 hbc' => by
      have hb : NO E b := (efNO _ _).mp hb0
      have hc'eq := suU hcc' (sVS c); subst hc'eq
      dsimp only [eval, pushValue] at hbc'
      rcases (hcc' b).mp hbc' with hbc | rfl
      · obtain ⟨ab, ac, h1, h2, hlt⟩ := ih b ((efNO _ _).mpr hb) hbc
        have h1' : Add E a b ab := (efA _ _ _ _).mp h1
        have h2' : Add E a c ac := (efA _ _ _ _).mp h2
        have hac : ac = aV a c := (aIff ha hc).mp h2'
        refine ⟨ab, sV ac, (efA _ _ _ _).mpr h1', (efA _ _ _ _).mpr ?_, (sVS ac ab).mpr (Or.inl hlt)⟩
        dsimp only [pushValue]
        rw [hac, ← aVs ha hc]; exact aVS ha (sVN hc)
      · refine ⟨aV a b, sV (aV a b), (efA _ _ _ _).mpr (aVS ha hb),
          (efA _ _ _ _).mpr ?_, (sVS _ _).mpr (Or.inr rfl)⟩
        dsimp only [pushValue]
        rw [← aVs ha hb]; exact aVS ha (sVN hb))
  intro c hc b hb hbc
  obtain ⟨ab, ac, h1, h2, hlt⟩ := h c hc b ((efNO _ _).mpr hb) hbc
  have hab : ab = aV a b := (aIff ha hb).mp ((efA _ _ _ _).mp h1)
  have hac : ac = aV a c := (aIff ha hc).mp ((efA _ _ _ _).mp h2)
  dsimp only [eval, pushValue] at hlt; rwa [← hab, ← hac]
private theorem addV_cancel_left {a b c : V}
    (ha : NO E a) (hb : NO E b) (hc : NO E c)
    (heq : aV a b = aV a c) : b = c := by
  rcases nTri b hb c hc with hlt | rfl | hgt
  · exact False.elim (mem_irrefl _ (heq ▸ addV_lt_addV_left ha c hc b hb hlt))
  · rfl
  · exact False.elim (mem_irrefl _ (heq ▸ addV_lt_addV_left ha b hb c hc hgt))
private theorem aVLd {a b : V} (ha : NO E a) (hb : NO E b) :
    ∀ c, NO E c → mV a (aV b c) = aV (mV a b) (mV a c) := by
  let body : Formula := .ex (.ex (.ex (.and (fAdd 5 3 2) (.and (fMul 4 3 1) (.and (fMul 4 2 0) (fAdd 6 1 0))))))
  let env : Nat → V := fun i => if i = 0 then a else if i = 1 then b else mV a b
  have h := omInd 3 body
    ⟨bfA (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
      ⟨bfM (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩ env
    (fun z hz =>
      ⟨b, z, mV a b, (efA _ _ _ _).mpr (adZ hb hz),
        (efM _ _ _ _).mpr (muZ ha hz),
        (efM _ _ _ _).mpr (mVS ha hb),
        (efA _ _ _ _).mpr (adZ (mVN ha hb) hz)⟩)
    (fun c c' hc hcc' ⟨bc, ac, abc, h1, h2, h3, h4⟩ => by
      have hc'eq := suU hcc' (sVS c); subst hc'eq
      have h1' : Add E b c bc := (efA _ _ _ _).mp h1
      have h2' : Mul E a c ac := (efM _ _ _ _).mp h2
      have h3' : Mul E a bc abc := (efM _ _ _ _).mp h3
      have h4'' : Add E (mV a b) ac abc := (efA _ _ _ _).mp h4
      have hbc : bc = aV b c := (aIff hb hc).mp h1'
      have hac : ac = mV a c := (mIff ha hc).mp h2'
      have habc : abc = mV a bc := (mIff ha (hbc ▸ aVN hb hc)).mp h3'
      have h4' : abc = aV (mV a b) ac := (aIff (mVN ha hb) (hac ▸ mVN ha hc)).mp h4''
      refine ⟨sV bc, aV ac a, aV abc a,
        (efA _ _ _ _).mpr (adS h1' hcc' (sVS bc)),
        (efM _ _ _ _).mpr (muS h2' hcc' (aVS (hac ▸ mVN ha hc) ha)),
        (efM _ _ _ _).mpr (muS h3' (sVS bc)
          (aVS (habc ▸ mVN ha (hbc ▸ aVN hb hc)) ha)),
        (efA _ _ _ _).mpr ?_⟩
      dsimp only [pushValue, env]
      rw [h4', aVa (mVN ha hb) (hac ▸ mVN ha hc) a ha]
      exact aVS (mVN ha hb) (aVN (hac ▸ mVN ha hc) ha))
  intro c hc
  obtain ⟨bc, ac, abc, h1, h2, h3, h4⟩ := h c hc
  have hbc : bc = aV b c := (aIff hb hc).mp ((efA _ _ _ _).mp h1)
  have hac : ac = mV a c := (mIff ha hc).mp ((efM _ _ _ _).mp h2)
  have h3' : abc = mV a bc := (mIff ha (hbc ▸ aVN hb hc)).mp ((efM _ _ _ _).mp h3)
  have h4' : abc = aV (mV a b) ac := (aIff (mVN ha hb) (hac ▸ mVN ha hc)).mp ((efA _ _ _ _).mp h4)
  rw [← hbc, ← h3', h4', hac]
private theorem two_mulV_eq_addV {a : V} (ha : NO E a) :
    mV (nV 2) a = aV a a := by
  let body : Formula := .ex (.and (fMul 2 1 0) (fAdd 1 1 0))
  have h := omInd 1 body ⟨bfM (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩
    (fun _ => (nV 2 : V))
    (fun z hz => ⟨z, (efM _ _ _ _).mpr (muZ (nVN 2) hz),
      (efA _ _ _ _).mpr (adZ (nZer hz) hz)⟩)
    (fun x x' hx hxx' ⟨m, hm, ha2⟩ => by
      have hx' := suU hxx' (sVS x); subst hx'
      have hm0 : Mul E (nV 2) x m := (efM _ _ _ _).mp hm
      have ha0 : Add E x x m := (efA _ _ _ _).mp ha2
      have hm' : m = mV (nV 2) x := (mIff (nVN 2) hx).mp hm0
      have ha' : m = aV x x := (aIff hx hx).mp ha0
      refine ⟨sV (sV m), (efM _ _ _ _).mpr ?_, (efA _ _ _ _).mpr ?_⟩
      · dsimp only [pushValue]
        have h2m : Add E m (nV 2) (sV (sV m)) := by
          have h0 := adZ (hm' ▸ mVN (nVN 2) hx) (zE)
          have h1 := adS h0 (sVS _) (sVS _)
          exact adS h1 (sVS _) (sVS _)
        exact muS hm0 hxx' h2m
      · dsimp only [pushValue]
        have hs1 := saV hx x hx
        have hs2 := aVs (sVN hx) hx
        rw [hs1, ← ha'] at hs2
        rw [← hs2]; exact aVS (sVN hx) (sVN hx))
  obtain ⟨m, hm, ha2⟩ := h a ha
  exact ((mIff (nVN 2) ha).mp ((efM _ _ _ _).mp hm)).symm.trans
    ((aIff ha ha).mp ((efA _ _ _ _).mp ha2))
private theorem two_mulV_lt {a b : V}
    (ha : NO E a) (hb : NO E b) (hlt : E a b) :
    E (mV (nV 2) a) (mV (nV 2) b) := by
  rw [two_mulV_eq_addV ha, two_mulV_eq_addV hb]
  have h1 := addV_lt_addV_left ha b hb a ha hlt
  have h2 := addV_lt_addV_left hb b hb a ha hlt
  rw [aVc hb a ha] at h2
  exact nat_lt_trans _ (aVN hb hb) _ _ h1 h2
private theorem tmInj {a b : V}
    (ha : NO E a) (hb : NO E b)
    (heq : mV (nV 2) a = mV (nV 2) b) : a = b := by
  rcases nTri a ha b hb with hlt | rfl | hgt
  · exact False.elim (mem_irrefl _ (heq ▸ two_mulV_lt ha hb hlt))
  · rfl
  · exact False.elim (mem_irrefl _ (heq ▸ two_mulV_lt hb ha hgt))
private theorem succ_mulV {s : V} (hs : NO E s) :
    ∀ x, NO E x → mV (sV s) x = aV (mV s x) x := by
  have hs1Nat := sVN hs
  let b2 : Formula := .ex (.ex (.and (fMul 3 2 1) (.and (fAdd 1 2 0) (fMul 4 2 0))))
  let e2 : Nat → V := fun i => if i = 0 then s else sV s
  have hm2 := omInd 2 b2
    ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩ e2
    (fun z hz =>
      ⟨z, z, (efM _ _ _ _).mpr (muZ hs hz),
        (efA _ _ _ _).mpr (adZ (nZer hz) hz),
        (efM _ _ _ _).mpr (muZ hs1Nat hz)⟩)
    (fun x x' hx hxx' ⟨sx, s1x, hm1, ha1, hm2⟩ => by
      have hx' := suU hxx' (sVS x); subst hx'
      have hm10 : Mul E s x sx := (efM _ _ _ _).mp hm1
      have ha10 : Add E sx x s1x := (efA _ _ _ _).mp ha1
      have hm20 : Mul E (sV s) x s1x := (efM _ _ _ _).mp hm2
      have hsx : sx = mV s x := (mIff hs hx).mp hm10
      have hs1x : s1x = aV sx x := (aIff (hsx ▸ mVN hs hx) hx).mp ha10
      have hm2' : s1x = mV (sV s) x := (mIff hs1Nat hx).mp hm20
      refine ⟨aV sx s, aV s1x (sV s),
        (efM _ _ _ _).mpr (muS hm10 hxx' (aVS (hsx ▸ mVN hs hx) hs)),
        (efA _ _ _ _).mpr ?_,
        (efM _ _ _ _).mpr (muS hm20 hxx' (aVS (hm2' ▸ mVN hs1Nat hx) hs1Nat))⟩
      dsimp only [pushValue, e2]
      have hsxNat : NO E sx := hsx ▸ mVN hs hx
      have hgoal : aV s1x (sV s) = aV (aV sx s) (sV x) := by
        rw [hs1x, aVs (aVN hsxNat hx) hs,
          aVs (aVN hsxNat hs) hx,
          aVa hsxNat hx s hs, aVa hsxNat hs x hx,
          aVc hx s hs]
      rw [hgoal]; exact aVS (aVN hsxNat hs) (sVN hx))
  intro x hx
  obtain ⟨sx, s1x, hm1, ha1, hm2⟩ := hm2 x hx
  have hsx : sx = mV s x := (mIff hs hx).mp ((efM _ _ _ _).mp hm1)
  have hs1x : s1x = aV sx x := (aIff (hsx ▸ mVN hs hx) hx).mp ((efA _ _ _ _).mp ha1)
  have hm2' : s1x = mV (sV s) x := (mIff hs1Nat hx).mp ((efM _ _ _ _).mp hm2)
  rw [← hm2', hs1x, hsx]
private theorem tri_succ_mulV {s : V} (hs : NO E s) :
    mV (sV s) (sV (sV s)) =
      aV (mV s (sV s)) (mV (nV 2) (sV s)) := by
  have hs1 := sVN hs
  rw [two_mulV_eq_addV hs1, mVs hs1 hs1,
    succ_mulV hs (sV s) hs1,
    aVa (mVN hs hs1) hs1 (sV s) hs1]
private theorem triH :
    ∀ s, NO E s → ∃ q, NO E q ∧
      mV (nV 2) q = mV s (sV s) := by
  let body : Formula := .ex (.ex (.ex (.and (fNatObject 2) (.and (fSucc 3 1) (.and (fMul 4 2 0) (fMul 3 1 0))))))
  have h := omInd 1 body
    ⟨bfNO (by omega), ⟨bfS (by omega) (by omega),
      ⟨bfM (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩⟩
    (fun _ => (nV 2 : V))
    (fun z hz => by
      have hzeq : z = zV := emU hz (zE)
      have hz0 : mV (zV : V) (sV (zV : V)) = zV := by
        rw [mVs (zN) (zN),
          mVz (zN), aVz (zN)]
      refine ⟨zV, sV (zV), zV,
        (efNO _ _).mpr (zN),
        (efS _ _ _).mpr (by dsimp only [pushValue]; rw [hzeq]; exact sVS _),
        (efM _ _ _ _).mpr (muZ (nVN 2) (zE)),
        (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]; rw [hzeq]
      have hspec : Mul E zV (sV zV) (mV zV (sV zV)) := mVS (zN) (sVN (zN))
      rwa [hz0] at hspec)
    (fun s s' hs hss' ⟨q, s1, p, hq, hs1, h2q, hsp⟩ => by
      have hs'eq := suU hss' (sVS s); subst hs'eq
      have hs1eq := suU ((efS _ _ _).mp hs1) (sVS s); subst hs1eq
      have hqNat : NO E q := (efNO _ _).mp hq
      have h2q' : p = mV (nV 2) q := (mIff (nVN 2) hqNat).mp ((efM _ _ _ _).mp h2q)
      have hsp' : p = mV s (sV s) := (mIff hs (sVN hs)).mp ((efM _ _ _ _).mp hsp)
      have hs1Nat := sVN hs
      have hq'Nat := aVN hqNat hs1Nat
      have hcalc : mV (nV 2) (aV q (sV s)) =
          mV (sV s) (sV (sV s)) := by
        rw [aVLd (nVN 2) hqNat (sV s) hs1Nat,
          ← h2q', hsp', ← tri_succ_mulV hs]
      refine ⟨aV q (sV s), sV (sV s),
        mV (nV 2) (aV q (sV s)),
        (efNO _ _).mpr hq'Nat, (efS _ _ _).mpr (sVS _),
        (efM _ _ _ _).mpr (mVS (nVN 2) hq'Nat),
        (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]
      rw [hcalc]; exact mVS hs1Nat (sVN hs1Nat))
  intro s hs
  obtain ⟨q, s1, p, hq, hs1, h2q, hsp⟩ := h s hs
  have hs1eq := suU ((efS _ _ _).mp hs1) (sVS s); subst hs1eq
  have hqNat : NO E q := (efNO _ _).mp hq
  exact ⟨q, hqNat, ((mIff (nVN 2) hqNat).mp ((efM _ _ _ _).mp h2q)).symm.trans
    ((mIff hs (sVN hs)).mp ((efM _ _ _ _).mp hsp))⟩
private theorem cEqF {a b p : V}
    (hc : Cantor E a b p) :
    mV (nV 2) p =
      aV (mV (aV a b) (sV (aV a b)))
        (mV (nV 2) b) := by
  rcases hc with ⟨ha, hb, hp, two, sum, next, prod, tb, tz, tot, h2, hadd, hs, hm1, hm2, hm3, ha2, heq⟩
  have := nmU h2 (nVnm 2); subst this
  have := (aIff ha hb).mp hadd; subst this
  have := suU hs (sVS _); subst this
  have := (mIff (aVN ha hb) (sVN (aVN ha hb))).mp hm1; subst this
  have := (mIff (nVN 2) hb).mp hm2; subst this
  have := (aIff (mVN (aVN ha hb) (sVN (aVN ha hb)))
    (mVN (nVN 2) hb)).mp ha2; subst this
  exact ((mIff (nVN 2) hp).mp hm3).symm.trans heq
private theorem cantor_of_formula {a b p : V}
    (ha : NO E a) (hb : NO E b) (hp : NO E p)
    (heq : mV (nV 2) p =
      aV (mV (aV a b) (sV (aV a b)))
        (mV (nV 2) b)) : Cantor E a b p :=
  let s := aV a b
  have hs := aVN ha hb
  ⟨ha, hb, hp, nV 2, s, sV s,
    mV s (sV s), mV (nV 2) b,
    mV (nV 2) p,
    aV (mV s (sV s)) (mV (nV 2) b),
    nVnm 2, aVS ha hb, sVS s,
    mVS hs (sVN hs), mVS (nVN 2) hb,
    mVS (nVN 2) hp,
    aVS (mVN hs (sVN hs)) (mVN (nVN 2) hb),
    heq⟩
private theorem cEx {a b : V}
    (ha : NO E a) (hb : NO E b) : ∃ p, Cantor E a b p := by
  let s := aV a b
  have hs := aVN ha hb
  obtain ⟨q, hq, h2q⟩ := triH s hs
  let p := aV q b
  have hp := aVN hq hb
  refine ⟨p, cantor_of_formula ha hb hp ?_⟩
  rw [aVLd (nVN 2) hq b hb, h2q]
private theorem cUnq {a b p₁ p₂ : V}
    (h1 : Cantor E a b p₁) (h2 : Cantor E a b p₂) : p₁ = p₂ :=
  tmInj h1.2.2.1 h2.2.2.1 ((cEqF h1).trans (cEqF h2).symm)
private def fNumeralBin (k x : Nat) : Formula :=
  if k = 0 then fEmpty x
  else if k = 1 then .ex (.and (fEmpty 0) (fSucc 0 (x + 1)))
  else if k % 2 = 0 then .ex (.and (fNumeralBin (k / 2) 0) (fAdd 0 0 (x + 1)))
  else .ex (.ex (.and (fNumeralBin (k / 2) 1) (.and (fAdd 1 1 0) (fSucc 0 (x + 2)))))
termination_by k
private theorem bound_fNumeralBin (k x n : Nat) (hx : x < n) : Bound (fNumeralBin k x) n := by
  unfold fNumeralBin
  split
  · exact bfE hx
  · split
    · exact ⟨bfE (by omega), bfS (by omega) (by omega)⟩
    · split
      · exact ⟨bound_fNumeralBin (k / 2) 0 (n + 1) (by omega), bfA (by omega) (by omega) (by omega)⟩
      · exact ⟨bound_fNumeralBin (k / 2) 1 (n + 2) (by omega), ⟨bfA (by omega) (by omega) (by omega), bfS (by omega) (by omega)⟩⟩
termination_by k
private theorem efNB (k x : Nat) (s : Nat → V) :
    eval E (fNumeralBin k x) s ↔ Numeral E k (s x) := by
  unfold fNumeralBin
  split
  · next h0 => subst h0; exact Iff.rfl
  · next h0 =>
    split
    · next h1 =>
      subst h1
      exact ⟨fun ⟨y, hy, hs⟩ => ⟨y, hy, (efS _ _ _).mp hs⟩,
             fun ⟨y, hy, hs⟩ => ⟨y, hy, (efS _ _ _).mpr hs⟩⟩
    · next h1 =>
      split
      · next hev =>
        have hk : k / 2 + k / 2 = k := by omega
        constructor
        · rintro ⟨y, hy, hadd⟩
          have hy' : Numeral E (k / 2) y := (efNB (k / 2) 0 _).mp hy
          have hyeq : y = nV (k / 2) := nmU hy' (nVnm (k / 2))
          have hadd' : Add E y y (s x) := (efA _ _ _ _).mp hadd
          rw [hyeq] at hadd'
          have hsx : s x = nV k := ((aIff (nVN _) (nVN _)).mp hadd').trans
            (by rw [addV_numV, hk])
          rw [hsx]; exact nVnm k
        · intro hnk
          have hsx : s x = nV k := nmU hnk (nVnm k)
          refine ⟨nV (k / 2), (efNB (k / 2) 0 _).mpr (nVnm (k / 2)),
            (efA _ _ _ _).mpr ?_⟩
          dsimp only [pushValue]
          have hspec : Add E (nV (k / 2)) (nV (k / 2)) (aV (nV (k / 2)) (nV (k / 2))) := aVS (nVN (k / 2)) (nVN (k / 2))
          rw [addV_numV, hk, ← hsx] at hspec; exact hspec
      · next hodd =>
        have hk : k / 2 + k / 2 + 1 = k := by omega
        constructor
        · rintro ⟨y, z, hy, hadd, hsucc⟩
          have hy' : Numeral E (k / 2) y := (efNB (k / 2) 1 _).mp hy
          have hyeq : y = nV (k / 2) := nmU hy' (nVnm (k / 2))
          have hadd' : Add E y y z := (efA _ _ _ _).mp hadd
          rw [hyeq] at hadd'
          have hzeq : z = nV (k / 2 + k / 2) := ((aIff (nVN _) (nVN _)).mp hadd').trans (addV_numV _ _)
          have hsucc' : Succ E z (s x) := (efS _ _ _).mp hsucc
          rw [hzeq] at hsucc'
          have hnum : sV (nV (k / 2 + k / 2) : V) = nV k := by
            have : (nV (k / 2 + k / 2 + 1) : V) = sV (nV (k / 2 + k / 2)) := rfl
            rw [← this, hk]
          have hsx : s x = nV k := (suU hsucc' (sVS _)).trans hnum
          rw [hsx]; exact nVnm k
        · intro hnk
          have hsx : s x = nV k := nmU hnk (nVnm k)
          refine ⟨nV (k / 2), nV (k / 2 + k / 2),
            (efNB (k / 2) 1 _).mpr (nVnm (k / 2)),
            (efA _ _ _ _).mpr (by
              dsimp only [pushValue]
              have hspec : Add E (nV (k / 2)) (nV (k / 2)) (aV (nV (k / 2)) (nV (k / 2))) := aVS (nVN (k / 2)) (nVN (k / 2))
              rwa [addV_numV] at hspec),
            (efS _ _ _).mpr (by
              dsimp only [pushValue]
              have hspec : Succ E (nV (k / 2 + k / 2)) (sV (nV (k / 2 + k / 2))) := sVS (nV (k / 2 + k / 2))
              have hnum : sV (nV (k / 2 + k / 2) : V) = nV k := by
                have : (nV (k / 2 + k / 2 + 1) : V) = sV (nV (k / 2 + k / 2)) := rfl
                rw [← this, hk]
              rw [hnum, ← hsx] at hspec; exact hspec)⟩
termination_by k
private def fBitCons (bit : Bool) (x y : Nat) : Formula :=
  .ex (.ex (.ex (.and (fNumeral (if bit then 1 else 0) 2)
    (.and (fNumeral 2 1) (.and (fMul 1 (x + 3) 0) (fAdd 2 0 (y + 3)))))))
private theorem bound_fBitCons (bit : Bool) {x y n : Nat} (hx : x < n) (hy : y < n) : Bound (fBitCons bit x y) n :=
  ⟨bound_fNumeral (by omega), ⟨bound_fNumeral (by omega), ⟨bfM (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩
private theorem eval_fBitCons (bit : Bool) (x y : Nat) (s : Nat → V) :
    eval E (fBitCons bit x y) s ↔ BitCons E bit (s x) (s y) :=
  ⟨fun ⟨b, two, tw, h1, h2, h3, h4⟩ =>
    ⟨b, two, tw, (efN _ _ _).mp h1, (efN _ _ _).mp h2, (efM _ _ _ _).mp h3, (efA _ _ _ _).mp h4⟩,
   fun ⟨b, two, tw, h1, h2, h3, h4⟩ =>
    ⟨b, two, tw, (efN _ _ _).mpr h1, (efN _ _ _).mpr h2, (efM _ _ _ _).mpr h3, (efA _ _ _ _).mpr h4⟩⟩
private def fConfCode (q l r c : Nat) : Formula :=
  .ex (.and (fCantor (l + 1) (r + 1) 0) (fCantor (q + 1) 0 (c + 1)))
private theorem bound_fConfCode {q l r c n : Nat} (hq : q < n) (hl : l < n) (hr : r < n) (hc : c < n) :
    Bound (fConfCode q l r c) n :=
  ⟨bfC (by omega) (by omega) (by omega), bfC (by omega) (by omega) (by omega)⟩
private theorem eval_fConfCode (q l r c : Nat) (s : Nat → V) :
    eval E (fConfCode q l r c) s ↔ NumericConfCode E ⟨s q, s l, s r⟩ (s c) :=
  ⟨fun ⟨lr, h1, h2⟩ => ⟨lr, (efC _ _ _ _).mp h1, (efC _ _ _ _).mp h2⟩,
   fun ⟨lr, h1, h2⟩ => ⟨lr, (efC _ _ _ _).mpr h1, (efC _ _ _ _).mpr h2⟩⟩
private def fRowBranch (read : Bool) (row : PalomarZF207History.Row) (sl sr tq tl tr : Nat) : Formula :=
  match row with
  | none => .bot
  | some (w, true, next) =>
    .ex (.and (fBitCons read 0 (sr + 1)) (.and (fNumeralBin next (tq + 1))
      (.and (fBitCons w (sl + 1) (tl + 1)) (.eq (tr + 1) 0))))
  | some (w, false, next) =>
    .ex (.ex (.ex (.and (fBitCons read 2 (sr + 3)) (.and (fNumeralBin next (tq + 3))
      (.and (fBitCons w 2 0) (.and (.eq (tl + 3) 1)
        (.or (.and (fBitCons false 1 (sl + 3)) (fBitCons false 0 (tr + 3)))
             (.and (fBitCons true 1 (sl + 3)) (fBitCons true 0 (tr + 3))))))))))
private theorem bound_fRowBranch (read : Bool) (row : PalomarZF207History.Row) {sl sr tq tl tr n : Nat}
    (hsl : sl < n) (hsr : sr < n) (htq : tq < n) (htl : tl < n) (htr : tr < n) :
    Bound (fRowBranch read row sl sr tq tl tr) n := by
  cases row with
  | none => trivial
  | some x =>
  rcases x with ⟨w, d, next⟩
  cases d with
  | true => exact ⟨bound_fBitCons _ (by omega) (by omega), ⟨bound_fNumeralBin _ _ _ (by omega), ⟨bound_fBitCons _ (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
  | false => exact ⟨bound_fBitCons _ (by omega) (by omega), ⟨bound_fNumeralBin _ _ _ (by omega), ⟨bound_fBitCons _ (by omega) (by omega),
    ⟨⟨by omega, by omega⟩, ⟨⟨bound_fBitCons _ (by omega) (by omega), bound_fBitCons _ (by omega) (by omega)⟩,
      ⟨bound_fBitCons _ (by omega) (by omega), bound_fBitCons _ (by omega) (by omega)⟩⟩⟩⟩⟩⟩
private theorem eval_fRowBranch (read : Bool) (row : PalomarZF207History.Row)
    (sq sl sr tq tl tr : Nat) (s : Nat → V) :
    eval E (fRowBranch read row sl sr tq tl tr) s ↔
      ∃ w d next, row = some (w, d, next) ∧
        Move E read w d next ⟨s sq, s sl, s sr⟩ ⟨s tq, s tl, s tr⟩ := by
  cases row with
  | none => exact ⟨False.elim, fun ⟨_, _, _, h, _⟩ => by contradiction⟩
  | some x =>
  rcases x with ⟨w, d, next⟩
  cases d with
  | true =>
    constructor
    · rintro ⟨r, h1, h2, h3, h4⟩
      exact ⟨w, true, next, rfl, r, (eval_fBitCons _ _ _ _).mp h1, (efNB next (tq + 1) _).mp h2,
        (eval_fBitCons w (sl + 1) (tl + 1) _).mp h3, h4⟩
    · rintro ⟨w', d', next', heq, hmv⟩
      injection heq with h1'; cases h1'
      rcases hmv with ⟨r, h1, h2, h3, h4⟩
      exact ⟨r, (eval_fBitCons _ _ _ _).mpr h1, (efNB _ _ _).mpr h2,
        (eval_fBitCons _ _ _ _).mpr h3, h4⟩
  | false =>
    constructor
    · rintro ⟨r, l, mid, h1, h2, h3, h4, (⟨h5, h6⟩ | ⟨h5, h6⟩)⟩
      · exact ⟨w, false, next, rfl, r, (eval_fBitCons _ _ _ _).mp h1, (efNB next (tq + 3) _).mp h2,
          l, false, mid, (eval_fBitCons _ _ _ _).mp h5, h4, (eval_fBitCons _ _ _ _).mp h3, (eval_fBitCons _ _ _ _).mp h6⟩
      · exact ⟨w, false, next, rfl, r, (eval_fBitCons _ _ _ _).mp h1, (efNB next (tq + 3) _).mp h2,
          l, true, mid, (eval_fBitCons _ _ _ _).mp h5, h4, (eval_fBitCons _ _ _ _).mp h3, (eval_fBitCons _ _ _ _).mp h6⟩
    · rintro ⟨w', d', next', heq, hmv⟩
      injection heq with h1'; cases h1'
      rcases hmv with ⟨r, h1, h2, l, bit, mid, h5, h4, h3, h6⟩
      refine ⟨r, l, mid, (eval_fBitCons _ _ _ _).mpr h1, (efNB _ _ _).mpr h2,
        (eval_fBitCons _ _ _ _).mpr h3, h4, ?_⟩
      cases bit with
      | false => exact Or.inl ⟨(eval_fBitCons _ _ _ _).mpr h5, (eval_fBitCons _ _ _ _).mpr h6⟩
      | true => exact Or.inr ⟨(eval_fBitCons _ _ _ _).mpr h5, (eval_fBitCons _ _ _ _).mpr h6⟩
private def fRows (sq sl sr tq tl tr : Nat) : Nat → List (PalomarZF207History.Row × PalomarZF207History.Row) → Formula
  | _, [] => .bot
  | q, (r0, r1) :: rest =>
    .or (.and (fNumeralBin q sq) (.or (fRowBranch false r0 sl sr tq tl tr) (fRowBranch true r1 sl sr tq tl tr)))
        (fRows sq sl sr tq tl tr (q + 1) rest)
private theorem bound_fRows (sq sl sr tq tl tr : Nat) : ∀ (q : Nat) (rows : List (PalomarZF207History.Row × PalomarZF207History.Row)) {n : Nat},
    sq < n → sl < n → sr < n → tq < n → tl < n → tr < n → Bound (fRows sq sl sr tq tl tr q rows) n
  | _, [], _, _, _, _, _, _, _ => trivial
  | q, (r0, r1) :: rest, n, h1, h2, h3, h4, h5, h6 =>
    ⟨⟨bound_fNumeralBin q sq n h1, ⟨bound_fRowBranch false r0 h2 h3 h4 h5 h6, bound_fRowBranch true r1 h2 h3 h4 h5 h6⟩⟩,
     bound_fRows sq sl sr tq tl tr (q + 1) rest h1 h2 h3 h4 h5 h6⟩
private theorem eval_fRows (sq sl sr tq tl tr : Nat) (s : Nat → V) :
    ∀ (q0 : Nat) (rows : List (PalomarZF207History.Row × PalomarZF207History.Row)),
      eval E (fRows sq sl sr tq tl tr q0 rows) s ↔
        ∃ i, i < rows.length ∧ Numeral E (q0 + i) (s sq) ∧
          ∃ read w d next,
            (if read then (rows.getD i (none, none)).2 else (rows.getD i (none, none)).1) = some (w, d, next) ∧
            Move E read w d next ⟨s sq, s sl, s sr⟩ ⟨s tq, s tl, s tr⟩
  | _, [] => ⟨False.elim, fun ⟨_, hi, _⟩ => by simp at hi⟩
  | q0, (r0, r1) :: rest => by
    constructor
    · rintro (⟨hq0, hbr⟩ | hrest)
      · refine ⟨0, by simp, (efNB q0 sq s).mp hq0, ?_⟩
        rcases hbr with h0 | h1
        · obtain ⟨w, d, next, hr, hm⟩ := (eval_fRowBranch false r0 sq sl sr tq tl tr s).mp h0
          exact ⟨false, w, d, next, by simpa [List.getD] using hr, hm⟩
        · obtain ⟨w, d, next, hr, hm⟩ := (eval_fRowBranch true r1 sq sl sr tq tl tr s).mp h1
          exact ⟨true, w, d, next, by simpa [List.getD] using hr, hm⟩
      · obtain ⟨i, hi, hqi, read, w, d, next, hr, hm⟩ := (eval_fRows sq sl sr tq tl tr s (q0 + 1) rest).mp hrest
        refine ⟨i + 1, by simp; omega, by rwa [show q0 + (i + 1) = q0 + 1 + i by omega], read, w, d, next, ?_, hm⟩
        simpa [List.getD] using hr
    · rintro ⟨i, hi, hqi, read, w, d, next, hr, hm⟩
      cases i with
      | zero =>
        left
        refine ⟨(efNB q0 sq s).mpr (by simpa using hqi), ?_⟩
        cases read with
        | false => exact Or.inl ((eval_fRowBranch false r0 sq sl sr tq tl tr s).mpr ⟨w, d, next, by simpa [List.getD] using hr, hm⟩)
        | true => exact Or.inr ((eval_fRowBranch true r1 sq sl sr tq tl tr s).mpr ⟨w, d, next, by simpa [List.getD] using hr, hm⟩)
      | succ j =>
        right
        apply (eval_fRows sq sl sr tq tl tr s (q0 + 1) rest).mpr
        refine ⟨j, by simp at hi; omega, by rwa [show q0 + 1 + j = q0 + (j + 1) by omega], read, w, d, next, ?_, hm⟩
        simpa [List.getD] using hr
private theorem literalRows_len : literalRows.length = 207 := by
  have h1 : (literalRows.drop 100).length = 107 := rfl
  rw [List.length_drop] at h1; omega
private def fNumericStep (b a : Nat) : Formula :=
  .ex (.ex (.ex (.ex (.ex (.ex
    (.and (fConfCode 5 4 3 (b + 6))
      (.and (fConfCode 2 1 0 (a + 6))
        (.and (fNatObject 5) (.and (fNatObject 4) (.and (fNatObject 3)
          (.and (fNatObject 2) (.and (fNatObject 1) (.and (fNatObject 0)
            (fRows 5 4 3 2 1 0 0 literalRows))))))))))))))
private theorem bound_fNumericStep {b a n : Nat} (hb : b < n) (ha : a < n) : Bound (fNumericStep b a) n :=
  ⟨bound_fConfCode (by omega) (by omega) (by omega) (by omega),
    ⟨bound_fConfCode (by omega) (by omega) (by omega) (by omega),
      ⟨bfNO (by omega), ⟨bfNO (by omega), ⟨bfNO (by omega),
        ⟨bfNO (by omega), ⟨bfNO (by omega), ⟨bfNO (by omega),
          bound_fRows 5 4 3 2 1 0 0 literalRows (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fNumericStep (b a : Nat) (s : Nat → V) :
    eval E (fNumericStep b a) s ↔ NumericStep E (s b) (s a) := by
  constructor
  · rintro ⟨sq, sl, sr, tq, tl, tr, hc1, hc2, h1, h2, h3, h4, h5, h6, hrows⟩
    obtain ⟨i, hi, hqi, read, w, d, next, hr, hm⟩ := (eval_fRows 5 4 3 2 1 0 _ 0 literalRows).mp hrows
    rw [literalRows_len] at hi
    exact ⟨⟨sq, sl, sr⟩, ⟨tq, tl, tr⟩, (eval_fConfCode _ _ _ _ _).mp hc1, (eval_fConfCode _ _ _ _ _).mp hc2,
      ⟨(efNO _ _).mp h1, (efNO _ _).mp h2, (efNO _ _).mp h3⟩,
      ⟨(efNO _ _).mp h4, (efNO _ _).mp h5, (efNO _ _).mp h6⟩,
      ⟨i, hi⟩, by dsimp only [pushValue] at hqi; simpa using hqi, read, w, d, next, hr, hm⟩
  · rintro ⟨⟨sq, sl, sr⟩, ⟨tq, tl, tr⟩, hc1, hc2, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, q, hqi, read, w, d, next, hr, hm⟩
    refine ⟨sq, sl, sr, tq, tl, tr, (eval_fConfCode _ _ _ _ _).mpr hc1, (eval_fConfCode _ _ _ _ _).mpr hc2,
      (efNO _ _).mpr h1, (efNO _ _).mpr h2, (efNO _ _).mpr h3,
      (efNO _ _).mpr h4, (efNO _ _).mpr h5, (efNO _ _).mpr h6, ?_⟩
    apply (eval_fRows 5 4 3 2 1 0 _ 0 literalRows).mpr
    exact ⟨q.val, by rw [literalRows_len]; exact q.isLt, by dsimp only [pushValue]; simpa using hqi, read, w, d, next, hr, hm⟩
attribute [irreducible] fNumericStep
private def fInternalReach (c1 c2 : Nat) : Formula :=
  .ex (.ex (.ex (.ex
    (.and (fNatObject 3) (.and (fNatObject (c1 + 4)) (.and (fNatObject (c2 + 4))
      (.and (fEmpty 2) (.and (fSucc 3 1) (.and (fFunctionOn 0 1)
        (.and (fAt 0 2 (c1 + 4)) (.and (fAt 0 3 (c2 + 4))
          (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
            (.all (.imp (.mem 0 4)
              (.ex (.ex (.ex (.and (fSucc 3 2) (.and (fAt 4 3 1) (.and (fAt 4 2 0) (fNumericStep 1 0)))))))))))))))))))))
private theorem bound_fInternalReach {c1 c2 n : Nat} (h1 : c1 < n) (h2 : c2 < n) : Bound (fInternalReach c1 c2) n :=
  ⟨bfNO (by omega), ⟨bfNO (by omega), ⟨bfNO (by omega),
    ⟨bfE (by omega), ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
      ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
        ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
         ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨bound_fAt (by omega) (by omega) (by omega), bound_fNumericStep (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fInternalReach (c1 c2 : Nat) (s : Nat → V) :
    eval E (fInternalReach c1 c2) s ↔ InternalReach E (s c1) (s c2) := by
  constructor
  · rintro ⟨n, z, dom, f, hn, hc1, hc2, hz, hdom, hfun, hf0, hfn, hnat, hstep⟩
    refine ⟨n, (efNO _ _).mp hn, (efNO _ _).mp hc1, (efNO _ _).mp hc2,
      z, dom, f, hz, (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfn,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mp h1, (eval_fAt _ _ _ _).mp h2, (eval_fAt _ _ _ _).mp h3, (eval_fNumericStep _ _ _).mp h4⟩
  · rintro ⟨n, hn, hc1, hc2, z, dom, f, hz, hdom, hfun, hf0, hfn, hnat, hstep⟩
    refine ⟨n, z, dom, f, (efNO _ _).mpr hn, (efNO _ _).mpr hc1, (efNO _ _).mpr hc2,
      hz, (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfn,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, h1, h2, h3, h4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mpr h1, (eval_fAt _ _ _ _).mpr h2, (eval_fAt _ _ _ _).mpr h3, (eval_fNumericStep _ _ _).mpr h4⟩
attribute [irreducible] fInternalReach
private def fPow2 (a b : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b)
    (.ex (.ex (.ex (.ex (.ex
      (.and (fEmpty 4) (.and (fNumeral 1 3) (.and (fNumeral 2 2)
        (.and (fSucc (a + 5) 1) (.and (fFunctionOn 0 1)
          (.and (fAt 0 4 3) (.and (fAt 0 (a + 5) (b + 5))
            (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
              (.all (.imp (.mem 0 (a + 6))
                (.ex (.ex (.ex (.and (fSucc 3 2) (.and (fAt 4 3 1) (.and (fAt 4 2 0) (fMul 6 1 0)))))))))))))))))))))))
private theorem bound_fPow2 {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fPow2 a b) n :=
  ⟨bfNO ha, ⟨bfNO hb,
    ⟨bfE (by omega), ⟨bound_fNumeral (by omega), ⟨bound_fNumeral (by omega),
      ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
        ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
           ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
            ⟨bound_fAt (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fPow2 (a b : Nat) (s : Nat → V) : eval E (fPow2 a b) s ↔ Pow2 E (s a) (s b) := by
  constructor
  · rintro ⟨ha, hb, z, one, two, dom, f, hz, h1, h2, hdom, hfun, hf0, hfn, hnat, hstep⟩
    refine ⟨(efNO _ _).mp ha, (efNO _ _).mp hb,
      z, one, two, dom, f, hz, (efN _ _ _).mp h1, (efN _ _ _).mp h2,
      (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hfn,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, s1, s2, s3, s4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mp s1, (eval_fAt _ _ _ _).mp s2, (eval_fAt _ _ _ _).mp s3, (efM _ _ _ _).mp s4⟩
  · rintro ⟨ha, hb, z, one, two, dom, f, hz, h1, h2, hdom, hfun, hf0, hfn, hnat, hstep⟩
    refine ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb,
      z, one, two, dom, f, hz, (efN _ _ _).mpr h1, (efN _ _ _).mpr h2,
      (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hfn,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, s1, s2, s3, s4⟩ := hstep i hi
    exact ⟨j, x, y, (efS _ _ _).mpr s1, (eval_fAt _ _ _ _).mpr s2, (eval_fAt _ _ _ _).mpr s3, (efM _ _ _ _).mpr s4⟩
private def fOnes (a b : Nat) : Formula :=
  .and (fNatObject a) (.and (fNatObject b)
    (.ex (.ex (.and (fPow2 (a + 2) 1) (.and (fNumeral 1 0) (fAdd (b + 2) 0 1))))))
private theorem bound_fOnes {a b n : Nat} (ha : a < n) (hb : b < n) : Bound (fOnes a b) n :=
  ⟨bfNO ha, ⟨bfNO hb,
    ⟨bound_fPow2 (by omega) (by omega), ⟨bound_fNumeral (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩⟩
private theorem eval_fOnes (a b : Nat) (s : Nat → V) : eval E (fOnes a b) s ↔ Ones E (s a) (s b) :=
  ⟨fun ⟨ha, hb, p, one, h1, h2, h3⟩ => ⟨(efNO _ _).mp ha, (efNO _ _).mp hb,
    p, one, (eval_fPow2 _ _ _).mp h1, (efN _ _ _).mp h2, (efA _ _ _ _).mp h3⟩,
   fun ⟨ha, hb, p, one, h1, h2, h3⟩ => ⟨(efNO _ _).mpr ha, (efNO _ _).mpr hb,
    p, one, (eval_fPow2 _ _ _).mpr h1, (efN _ _ _).mpr h2, (efA _ _ _ _).mpr h3⟩⟩
private def fTailBitsV (t res : Nat) : Formula :=
  .and (fNatObject t) (.and (fNatObject res)
    (.ex (.ex (.ex (.ex (.ex
      (.and (fEmpty 4) (.and (fNumeralBin 6 3) (.and (fNumeralBin 8 2)
        (.and (fSucc (t + 5) 1) (.and (fFunctionOn 0 1)
          (.and (fAt 0 4 4) (.and (fAt 0 (t + 5) (res + 5))
            (.and (.all (.all (.imp (.mem 1 3) (.imp (fAt 2 1 0) (fNatObject 0)))))
              (.all (.imp (.mem 0 (t + 6))
                (.ex (.ex (.ex (.ex (.and (fSucc 4 3) (.and (fAt 5 4 2) (.and (fAt 5 3 1)
                  (.and (fMul 7 2 0) (fAdd 8 0 1)))))))))))))))))))))))))
private theorem bound_fTailBitsV {t res n : Nat} (ht : t < n) (hr : res < n) : Bound (fTailBitsV t res) n :=
  ⟨bfNO ht, ⟨bfNO hr,
    ⟨bfE (by omega), ⟨bound_fNumeralBin 6 3 _ (by omega), ⟨bound_fNumeralBin 8 2 _ (by omega),
      ⟨bfS (by omega) (by omega), ⟨bound_fFunctionOn (by omega) (by omega),
        ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
          ⟨⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega), bfNO (by omega)⟩⟩,
           ⟨⟨by omega, by omega⟩, ⟨bfS (by omega) (by omega), ⟨bound_fAt (by omega) (by omega) (by omega),
            ⟨bound_fAt (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
              bfA (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fTailBitsV (t res : Nat) (s : Nat → V) :
    eval E (fTailBitsV t res) s ↔ TailBitsV E (s t) (s res) := by
  constructor
  · rintro ⟨ht, hr, z, six, eight, dom, f, hz, h6, h8, hdom, hfun, hf0, hft, hnat, hstep⟩
    refine ⟨(efNO _ _).mp ht, (efNO _ _).mp hr,
      z, six, eight, dom, f, hz, (efNB 6 _ _).mp h6, (efNB 8 _ _).mp h8,
      (efS _ _ _).mp hdom, (eval_fFunctionOn _ _ _).mp hfun,
      (eval_fAt _ _ _ _).mp hf0, (eval_fAt _ _ _ _).mp hft,
      fun i x hi hix => (efNO _ _).mp (hnat i x hi ((eval_fAt _ _ _ _).mpr hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, p, s1, s2, s3, s4, s5⟩ := hstep i hi
    exact ⟨j, x, y, p, (efS _ _ _).mp s1, (eval_fAt _ _ _ _).mp s2, (eval_fAt _ _ _ _).mp s3,
      (efM _ _ _ _).mp s4, (efA _ _ _ _).mp s5⟩
  · rintro ⟨ht, hr, z, six, eight, dom, f, hz, h6, h8, hdom, hfun, hf0, hft, hnat, hstep⟩
    refine ⟨(efNO _ _).mpr ht, (efNO _ _).mpr hr,
      z, six, eight, dom, f, hz, (efNB 6 _ _).mpr h6, (efNB 8 _ _).mpr h8,
      (efS _ _ _).mpr hdom, (eval_fFunctionOn _ _ _).mpr hfun,
      (eval_fAt _ _ _ _).mpr hf0, (eval_fAt _ _ _ _).mpr hft,
      fun i x hi hix => (efNO _ _).mpr (hnat i x hi ((eval_fAt _ _ _ _).mp hix)),
      fun i hi => ?_⟩
    obtain ⟨j, x, y, p, s1, s2, s3, s4, s5⟩ := hstep i hi
    exact ⟨j, x, y, p, (efS _ _ _).mpr s1, (eval_fAt _ _ _ _).mpr s2, (eval_fAt _ _ _ _).mpr s3,
      (efM _ _ _ _).mpr s4, (efA _ _ _ _).mpr s5⟩
attribute [irreducible] fPow2
attribute [irreducible] fOnes
attribute [irreducible] fTailBitsV
private theorem nV_lt : ∀ a b : Nat, a < b → E (nV a : V) (nV b)
  | a, 0, h => by omega
  | a, b + 1, h => by
    have hsb : Succ E (nV b : V) (nV (b + 1)) := sVS (nV b)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · exact (hsb (nV a)).mpr (Or.inl (nV_lt a b hlt))
    · exact (hsb (nV a)).mpr (Or.inr rfl)
private theorem nV_inj {a b : Nat} (h : (nV a : V) = nV b) : a = b := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · exact False.elim (mem_irrefl (nV b : V) (h ▸ (nV_lt a b hlt : E (nV a) (nV b))))
  · exact heq
  · exact False.elim (mem_irrefl (nV a : V) (h.symm ▸ (nV_lt b a hgt : E (nV b) (nV a))))
private theorem terminal_of_ge_207 {q : Nat} (hq : 207 ≤ q) (l r : V) :
    Terminal E ⟨nV q, l, r⟩ := by
  intro i hi
  have heq : (nV i.val : V) = nV q := nmU (nVnm i.val) hi
  have := nV_inj heq
  omega
private theorem mulV_one {a : V} (ha : NO E a) : mV a (nV 1) = a := by
  show mV a (sV (zV : V)) = a
  rw [mVs ha (zN), mVz ha, zaV a ha]
private theorem zero_mulV : ∀ x, NO E x → mV (zV : V) x = zV := by
  let body : Formula := fMul 1 0 1
  have h := omInd 1 body (bfM (by omega) (by omega) (by omega)) (fun _ => (zV : V))
    (fun z hz => by
      have hze := emU hz zE; subst hze
      exact (efM _ _ _ _).mpr (muZ zN zE))
    (fun x x' hx hxx' ih => by
      have hx' := suU hxx' (sVS x); subst hx'
      have ih' : mV (zV : V) x = zV := ((mIff zN hx).mp ((efM _ _ _ _).mp ih)).symm
      apply (efM _ _ _ _).mpr
      dsimp only [pushValue]
      have hs := mVS (zN : NO E (zV : V)) (sVN hx)
      rwa [mVs zN hx, ih', aVz zN] at hs)
  intro x hx
  exact ((mIff zN hx).mp ((efM _ _ _ _).mp (h x hx))).symm
private theorem mVc {a b : V} (ha : NO E a) (hb : NO E b) : mV a b = mV b a := by
  let body : Formula := .ex (.and (fMul 2 1 0) (fMul 1 2 0))
  have h := omInd 1 body ⟨bfM (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩ (fun _ => a)
    (fun z hz => by
      have hzeq := emU hz zE; subst hzeq
      refine ⟨zV, (efM _ _ _ _).mpr (muZ ha zE), (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue]; have hs := mVS (zN : NO E (zV : V)) ha; rwa [zero_mulV a ha] at hs)
    (fun x x' hx hxx' ⟨p, h1, h2⟩ => by
      have hx' := suU hxx' (sVS x); subst hx'
      have h1e : p = mV a x := (mIff ha hx).mp ((efM _ _ _ _).mp h1)
      have h2e : p = mV x a := (mIff hx ha).mp ((efM _ _ _ _).mp h2)
      refine ⟨aV p a, (efM _ _ _ _).mpr ?_, (efM _ _ _ _).mpr ?_⟩
      · dsimp only [pushValue]; rw [h1e, ← mVs ha hx]; exact mVS ha (sVN hx)
      · dsimp only [pushValue]; rw [h2e, ← succ_mulV hx a ha]; exact mVS (sVN hx) ha)
  obtain ⟨p, h1, h2⟩ := h b hb
  exact ((mIff ha hb).mp ((efM _ _ _ _).mp h1)).symm.trans ((mIff hb ha).mp ((efM _ _ _ _).mp h2))
private theorem mVa {a b c : V} (ha : NO E a) (hb : NO E b) (hc : NO E c) :
    mV (mV a b) c = mV a (mV b c) := by
  let body : Formula := .ex (.ex (.and (fMul 4 2 1) (.and (fMul 3 1 0) (fMul 5 2 0))))
  let env : Nat → V := fun i => if i = 0 then a else if i = 1 then b else mV a b
  have h := omInd 3 body
    ⟨bfM (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩ env
    (fun z hz => by
      have hze := emU hz zE; subst hze
      exact ⟨zV, zV, (efM _ _ _ _).mpr (muZ hb zE), (efM _ _ _ _).mpr (muZ ha zE), (efM _ _ _ _).mpr (muZ (mVN ha hb) zE)⟩)
    (fun c c' hc hcc' ⟨bc, abc, h1, h2, h3⟩ => by
      have hc' := suU hcc' (sVS c); subst hc'
      have hbc : bc = mV b c := (mIff hb hc).mp ((efM _ _ _ _).mp h1)
      subst hbc
      have habc1 : abc = mV a (mV b c) := (mIff ha (mVN hb hc)).mp ((efM _ _ _ _).mp h2)
      have habc2 : abc = mV (mV a b) c := (mIff (mVN ha hb) hc).mp ((efM _ _ _ _).mp h3)
      refine ⟨aV (mV b c) b, aV abc (mV a b),
        (efM _ _ _ _).mpr (by dsimp only [pushValue, env]; rw [← mVs hb hc]; exact mVS hb (sVN hc)),
        (efM _ _ _ _).mpr (by
          dsimp only [pushValue, env]
          rw [habc1, ← aVLd ha (mVN hb hc) b hb]; exact mVS ha (aVN (mVN hb hc) hb)),
        (efM _ _ _ _).mpr (by
          dsimp only [pushValue, env]
          rw [habc2, ← mVs (mVN ha hb) hc]; exact mVS (mVN ha hb) (sVN hc))⟩)
  obtain ⟨bc, abc, h1, h2, h3⟩ := h c hc
  have hbc : bc = mV b c := (mIff hb hc).mp ((efM _ _ _ _).mp h1)
  subst hbc
  exact ((mIff (mVN ha hb) hc).mp ((efM _ _ _ _).mp h3)).symm.trans ((mIff ha (mVN hb hc)).mp ((efM _ _ _ _).mp h2))
private theorem one_mulV {a : V} (ha : NO E a) : mV (nV 1) a = a := by
  rw [mVc (nVN 1) ha, mulV_one ha]
private theorem mulV_numV (a : Nat) : ∀ b, mV (nV a : V) (nV b : V) = nV (a * b)
  | 0 => by simp only [Nat.mul_zero]; exact mVz (nVN a)
  | b + 1 => by
    show mV (nV a : V) (sV (nV b : V)) = nV (a * (b + 1))
    rw [mVs (nVN a) (nVN b), mulV_numV a b, addV_numV, Nat.mul_succ]
private theorem addV_cancel_right {a b c : V} (ha : NO E a) (hb : NO E b) (hc : NO E c)
    (h : aV a c = aV b c) : a = b := by
  rw [aVc ha c hc, aVc hb c hc] at h
  exact addV_cancel_left hc ha hb h
private theorem internalReach_trans {c1 c2 c3 : V}
    (h12 : InternalReach E c1 c2) (h23 : InternalReach E c2 c3) : InternalReach E c1 c3 :=
  (internal_startup_and_linkedHalts V E hZFC.ne hZFC.m).2.1 c1 c2 c3 h12 h23
private theorem internalReach_refl {c : V} (hc : NO E c) : InternalReach E c c := by
  obtain ⟨dom, hdom⟩ := exists_succ (zV : V)
  obtain ⟨f, hfun, hf0, hfat⟩ := functionOn_singleton (zE) hdom (a := c)
  exact ⟨zV, zN, hc, hc, zV, dom, f, zE, hdom, hfun, hf0, hf0,
    fun i x _ h => (hfat i x h).2 ▸ hc, fun i hi => False.elim (zE i hi)⟩
private theorem numericStep_nat {c1 c2 : V} (h : NumericStep E c1 c2) : NO E c1 ∧ NO E c2 := by
  rcases h with ⟨_, _, ⟨_, _, h1⟩, ⟨_, _, h2⟩, _⟩
  exact ⟨h1.2.2.1, h2.2.2.1⟩
private theorem internalReach_one {c1 c2 : V} (hs : NumericStep E c1 c2) : InternalReach E c1 c2 := by
  obtain ⟨hc1, hc2⟩ := numericStep_nat hs
  obtain ⟨f0, hfun0, hf0z, hfat0⟩ := functionOn_singleton (zE) (sVS (zV : V)) (a := c1)
  obtain ⟨f1, hfun1, hfat1⟩ := functionOn_extend hfun0 (sVS (nV 1 : V)) (y := c2)
  have h1s : Succ E (zV : V) (nV 1) := sVS (zV : V)
  refine ⟨nV 1, nVN 1, hc1, hc2, zV, nV 2, f1, zE, sVS (nV 1 : V), hfun1,
    (hfat1 zV c1).mpr (Or.inl hf0z), (hfat1 (nV 1) c2).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
  · intro i x _ hix
    rcases (hfat1 i x).mp hix with h0 | ⟨_, rfl⟩
    · exact (hfat0 i x h0).2 ▸ hc1
    · exact hc2
  · intro i hi
    rcases (h1s i).mp hi with hiz | rfl
    · exact False.elim (zE i hiz)
    · exact ⟨nV 1, c1, c2, h1s, (hfat1 zV c1).mpr (Or.inl hf0z),
        (hfat1 (nV 1) c2).mpr (Or.inr ⟨rfl, rfl⟩), hs⟩
private theorem pow2_zero : Pow2 E (zV : V) (nV 1) := by
  obtain ⟨f, hfun, hf0, hfat⟩ := functionOn_singleton (zE) (sVS (zV : V)) (a := (nV 1 : V))
  exact ⟨zN, nVN 1, zV, nV 1, nV 2, nV 1, f, zE, nVnm 1, nVnm 2, sVS (zV : V), hfun, hf0, hf0,
    fun i x _ h => (hfat i x h).2 ▸ nVN 1, fun i hi => False.elim (zE i hi)⟩
private theorem funAtU {f dom x y₁ y₂ : V} (hf : FunctionOn E f dom)
    (hx : E x dom) (h1 : At E f x y₁) (h2 : At E f x y₂) : y₁ = y₂ := by
  obtain ⟨w, _, hw⟩ := hf.1 x hx
  exact (hw y₁ h1).trans (hw y₂ h2).symm
private theorem pow2_succ {n p : V} (hp : Pow2 E n p) :
    Pow2 E (sV n) (mV (nV 2) p) := by
  rcases hp with ⟨hn, hpN, z, one, two, dom, f, hz, h1, h2, hdom, hfun, hf0, hfn, hnat, hstep⟩
  have hdomeq : dom = sV n := suU hdom (sVS n); subst hdomeq
  have h2eq : two = nV 2 := nmU h2 (nVnm 2); subst h2eq
  obtain ⟨f', hfun', hfat'⟩ := functionOn_extend hfun (sVS (sV n)) (y := mV (nV 2) p)
  refine ⟨sVN hn, mVN (nVN 2) hpN, z, one, nV 2, sV (sV n), f', hz, h1, nVnm 2,
    sVS (sV n), hfun', (hfat' z one).mpr (Or.inl hf0), (hfat' (sV n) _).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
  · intro i x _ hix
    rcases (hfat' i x).mp hix with h0 | ⟨_, rfl⟩
    · rcases h0 with ⟨q, hqf, hq⟩
      obtain ⟨i', x', hi', hq'⟩ := hfun.2 q hqf
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hq hq'
      exact hnat i x hi' ⟨q, hqf, hq⟩
    · exact mVN (nVN 2) hpN
  · intro i hi
    rcases (sVS n i).mp hi with hin | heq
    · obtain ⟨j, x, y, hij, hfx, hfy, hm⟩ := hstep i hin
      exact ⟨j, x, y, hij, (hfat' i x).mpr (Or.inl hfx), (hfat' j y).mpr (Or.inl hfy), hm⟩
    · subst heq
      exact ⟨sV i, p, mV (nV 2) p, sVS i, (hfat' i p).mpr (Or.inl hfn),
        (hfat' (sV i) _).mpr (Or.inr ⟨rfl, rfl⟩), mVS (nVN 2) hpN⟩
private theorem pow2_exists : ∀ n, NO E n → ∃ p, Pow2 E n p := by
  let body : Formula := .ex (fPow2 1 0)
  have h := omInd 0 body (bound_fPow2 (by omega) (by omega)) (fun _ => Classical.choice hZFC.ne)
    (fun z hz => by
      have hzeq : z = zV := emU hz zE; subst hzeq
      exact ⟨nV 1, (eval_fPow2 _ _ _).mpr pow2_zero⟩)
    (fun n n' _ hnn' ⟨p, hp⟩ => by
      have hn' := suU hnn' (sVS n); subst hn'
      exact ⟨mV (nV 2) p, (eval_fPow2 _ _ _).mpr (pow2_succ ((eval_fPow2 _ _ _).mp hp))⟩)
  intro n hn
  obtain ⟨p, hp⟩ := h n hn
  exact ⟨p, (eval_fPow2 _ _ _).mp hp⟩
private theorem pow2_unique : ∀ {n p₁ p₂ : V}, Pow2 E n p₁ → Pow2 E n p₂ → p₁ = p₂ := by
  intro n p₁ p₂ h1 h2
  rcases h1 with ⟨hn, _, z1, one1, two1, dom1, f1, hz1, ho1, ht1, hdom1, hfun1, hf10, hf1n, _, hstep1⟩
  rcases h2 with ⟨_, _, z2, one2, two2, dom2, f2, hz2, ho2, ht2, hdom2, hfun2, hf20, hf2n, _, hstep2⟩
  have hzeq := emU hz1 hz2; subst hzeq
  have h1eq := nmU ho1 ho2; subst h1eq
  have h2eq := nmU ht1 ht2; subst h2eq
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 5 2 1) (.imp (fAt 4 2 0) (.eq 1 0)))))
  let env : Nat → V := fun i => if i = 0 then dom1 else if i = 1 then f2 else f1
  have hB : Bound body 4 := ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
    ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
  have hind := omInd 3 body hB env
    (fun z hz _ x y hfx hfy => by
      have hzeq' := emU hz hz1; subst hzeq'
      have hzd : E z dom1 := (hdom1 z).mpr (by rcases nat_zero_le hz n hn with rfl | hlt; exact Or.inr rfl; exact Or.inl hlt)
      have hzd2 : E z dom2 := (hdom2 z).mpr ((hdom1 z).mp hzd)
      exact (funAtU hfun1 hzd ((eval_fAt _ _ _ _).mp hfx) hf10).trans
        (funAtU hfun2 hzd2 ((eval_fAt _ _ _ _).mp hfy) hf20).symm)
    (fun i i' hi hii' ih hi'd x y hfx hfy => by
      have hi'd' : E i' dom1 := hi'd
      have hin : E i n := by
        rcases (hdom1 i').mp hi'd' with hi'n | heq
        · exact nat_lt_trans n hn i i' ((hii' i).mpr (Or.inr rfl)) hi'n
        · exact heq ▸ (hii' i).mpr (Or.inr rfl)
      obtain ⟨j1, x1, y1, hij1, hfx1, hfy1, hm1⟩ := hstep1 i hin
      obtain ⟨j2, x2, y2, hij2, hfx2, hfy2, hm2⟩ := hstep2 i hin
      rw [suU hij1 hii'] at hfy1
      rw [suU hij2 hii'] at hfy2
      have hid : E i dom1 := (hdom1 i).mpr (Or.inl hin)
      have hxeq : x1 = x2 := ih hid x1 x2 ((eval_fAt _ _ _ _).mpr hfx1) ((eval_fAt _ _ _ _).mpr hfx2)
      subst hxeq
      have hyeq : y1 = y2 := muU hm1 hm2
      have hxx : x = y1 := funAtU hfun1 hi'd' ((eval_fAt _ _ _ _).mp hfx) hfy1
      have hyy : y = y2 := funAtU hfun2 ((hdom2 i').mpr ((hdom1 i').mp hi'd')) ((eval_fAt _ _ _ _).mp hfy) hfy2
      exact hxx.trans (hyeq.trans hyy.symm))
  exact hind n hn ((hdom1 n).mpr (Or.inr rfl)) p₁ p₂ ((eval_fAt _ _ _ _).mpr hf1n) ((eval_fAt _ _ _ _).mpr hf2n)
open Classical in
private noncomputable def p2V (n : V) : V :=
  if h : NO E n then Classical.choose (pow2_exists n h) else nV 1
private theorem p2VS {n : V} (hn : NO E n) : Pow2 E n (p2V n) := by
  classical
  unfold p2V; rw [dif_pos hn]; exact Classical.choose_spec (pow2_exists n hn)
private theorem p2VN {n : V} (hn : NO E n) : NO E (p2V n) := (p2VS hn).2.1
private theorem p2V_iff {n p : V} (hn : NO E n) : Pow2 E n p ↔ p = p2V n :=
  ⟨fun h => pow2_unique h (p2VS hn), fun h => h ▸ p2VS hn⟩
private theorem p2V_zero : p2V (zV : V) = nV 1 :=
  pow2_unique (p2VS zN) pow2_zero
private theorem p2V_succ {n : V} (hn : NO E n) : p2V (sV n) = mV (nV 2) (p2V n) :=
  pow2_unique (p2VS (sVN hn)) (pow2_succ (p2VS hn))
private theorem p2V_add {a : V} (ha : NO E a) :
    ∀ b, NO E b → p2V (aV a b) = mV (p2V a) (p2V b) := by
  let body : Formula := .ex (.ex (.ex (.and (fAdd 4 3 2) (.and (fPow2 2 1) (.and (fPow2 3 0) (fMul 5 0 1))))))
  let env : Nat → V := fun i => if i = 0 then a else p2V a
  have hB : Bound body 3 := ⟨bfA (by omega) (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
    ⟨bound_fPow2 (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩⟩
  have h := omInd 2 body hB env
    (fun z hz => by
      have hzeq : z = zV := emU hz zE; subst hzeq
      refine ⟨a, p2V a, nV 1, (efA _ _ _ _).mpr (adZ ha zE), (eval_fPow2 _ _ _).mpr (p2VS ha),
        (eval_fPow2 _ _ _).mpr pow2_zero, (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue, env]; have := mVS (p2VN ha) (nVN 1); rwa [mulV_one (p2VN ha)] at this)
    (fun b b' hb hbb' ⟨s, ps, pb, hs, hps, hpb, hm⟩ => by
      have hb' := suU hbb' (sVS b); subst hb'
      have hse := (aIff ha hb).mp ((efA _ _ _ _).mp hs); subst hse
      have hpse := (p2V_iff (aVN ha hb)).mp ((eval_fPow2 _ _ _).mp hps); subst hpse
      have hpbe := (p2V_iff hb).mp ((eval_fPow2 _ _ _).mp hpb); subst hpbe
      have hme : p2V (aV a b) = mV (p2V a) (p2V b) := (mIff (p2VN ha) (p2VN hb)).mp ((efM _ _ _ _).mp hm)
      refine ⟨sV (aV a b), mV (nV 2) (p2V (aV a b)), mV (nV 2) (p2V b),
        (efA _ _ _ _).mpr (adS (aVS ha hb) (sVS b) (sVS _)),
        (eval_fPow2 _ _ _).mpr (pow2_succ (p2VS (aVN ha hb))),
        (eval_fPow2 _ _ _).mpr (pow2_succ (p2VS hb)), (efM _ _ _ _).mpr ?_⟩
      dsimp only [pushValue, env]
      have hcalc : mV (p2V a) (mV (nV 2) (p2V b)) = mV (nV 2) (p2V (aV a b)) := by
        rw [hme, mVc (nVN 2) (p2VN hb), ← mVa (p2VN ha) (p2VN hb) (nVN 2), mVc (mVN (p2VN ha) (p2VN hb)) (nVN 2)]
      rw [← hcalc]; exact mVS (p2VN ha) (mVN (nVN 2) (p2VN hb)))
  intro b hb
  obtain ⟨s, ps, pb, hs, hps, hpb, hm⟩ := h b hb
  have hse := (aIff ha hb).mp ((efA _ _ _ _).mp hs); subst hse
  have hpse := (p2V_iff (aVN ha hb)).mp ((eval_fPow2 _ _ _).mp hps); subst hpse
  have hpbe := (p2V_iff hb).mp ((eval_fPow2 _ _ _).mp hpb); subst hpbe
  exact (mIff (p2VN ha) (p2VN hb)).mp ((efM _ _ _ _).mp hm)
private theorem p2V_num : ∀ k : Nat, p2V (nV k : V) = nV (2 ^ k)
  | 0 => p2V_zero
  | k + 1 => by
    show p2V (sV (nV k : V)) = nV (2 ^ (k + 1))
    rw [p2V_succ (nVN k), p2V_num k, mulV_numV, Nat.pow_succ, Nat.mul_comm]
private theorem p2V_pos : ∀ n, NO E n → ¬ Empty E (p2V n) := by
  let body : Formula := .ex (.and (fPow2 1 0) (fNot (fEmpty 0)))
  have h := omInd 0 body ⟨bound_fPow2 (by omega) (by omega), bound_fNot (bfE (by omega))⟩
    (fun _ => Classical.choice hZFC.ne)
    (fun z hz => by
      have hzeq : z = zV := emU hz zE; subst hzeq
      exact ⟨nV 1, (eval_fPow2 _ _ _).mpr pow2_zero, fun h0 => h0 zV ((sVS (zV : V) zV).mpr (Or.inr rfl))⟩)
    (fun n n' hn hnn' ⟨p, hp, hne⟩ => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hp' := (eval_fPow2 _ _ _).mp hp
      have hpe := (p2V_iff hn).mp hp'; subst hpe
      refine ⟨mV (nV 2) (p2V n), (eval_fPow2 _ _ _).mpr (pow2_succ hp'), fun h0 => ?_⟩
      rcases nCas (p2V n) (p2VN hn) with hze | ⟨q, hqN, hqs⟩
      · exact hne hze
      · have hqeq := suU hqs (sVS q)
        have h0' : Empty E (mV (nV 2) (p2V n)) := h0
        rw [hqeq, mVs (nVN 2) hqN] at h0'
        have : aV (mV (nV 2) q) (nV 2) = sV (sV (mV (nV 2) q)) := by
          show aV (mV (nV 2) q) (sV (sV (zV : V))) = _
          rw [aVs (mVN (nVN 2) hqN) (sVN zN), aVs (mVN (nVN 2) hqN) zN, aVz (mVN (nVN 2) hqN)]
        rw [this] at h0'
        exact h0' (sV (mV (nV 2) q)) ((sVS _ _).mpr (Or.inr rfl)))
  intro n hn
  obtain ⟨p, hp, hne⟩ := h n hn
  have hpe : p = p2V n := (p2V_iff hn).mp ((eval_fPow2 _ _ _).mp hp)
  exact fun h0 => hne (by show Empty E p; rwa [hpe])
private theorem ones_exists {n : V} (hn : NO E n) : ∃ o, Ones E n o := by
  rcases nCas (p2V n) (p2VN hn) with hz | ⟨o, hoN, hos⟩
  · exact False.elim (p2V_pos n hn hz)
  · refine ⟨o, hn, hoN, p2V n, nV 1, p2VS hn, nVnm 1, ?_⟩
    have := adS (adZ hoN zE) (sVS (zV : V)) hos; exact this
private theorem ones_unique {n o₁ o₂ : V} (h1 : Ones E n o₁) (h2 : Ones E n o₂) : o₁ = o₂ := by
  rcases h1 with ⟨hn, ho1, p1, one1, hp1, hone1, ha1⟩
  rcases h2 with ⟨_, ho2, p2, one2, hp2, hone2, ha2⟩
  have := pow2_unique hp1 hp2; subst this
  have := nmU hone1 hone2; subst this
  have h1e := (aIff ho1 (nVN 1)).mp (nmU hone1 (nVnm 1) ▸ ha1)
  have h2e := (aIff ho2 (nVN 1)).mp (nmU hone1 (nVnm 1) ▸ ha2)
  exact addV_cancel_right ho1 ho2 (nVN 1) (h1e.symm.trans h2e)
open Classical in
private noncomputable def oV (n : V) : V :=
  if h : NO E n then Classical.choose (ones_exists h) else zV
private theorem oVS {n : V} (hn : NO E n) : Ones E n (oV n) := by
  classical
  unfold oV; rw [dif_pos hn]; exact Classical.choose_spec (ones_exists hn)
private theorem oVN {n : V} (hn : NO E n) : NO E (oV n) := (oVS hn).2.1
private theorem oV_iff {n o : V} (hn : NO E n) : Ones E n o ↔ o = oV n :=
  ⟨fun h => ones_unique h (oVS hn), fun h => h ▸ oVS hn⟩
private theorem oV_add_one {n : V} (hn : NO E n) : aV (oV n) (nV 1) = p2V n := by
  rcases oVS hn with ⟨_, hoN, p, one, hp, hone, ha⟩
  have := (p2V_iff hn).mp hp; subst this
  have := nmU hone (nVnm 1); subst this
  exact ((aIff hoN (nVN 1)).mp ha).symm
private theorem oV_of_add_one {n o : V} (hn : NO E n) (ho : NO E o) (h : aV o (nV 1) = p2V n) :
    o = oV n :=
  addV_cancel_right ho (oVN hn) (nVN 1) (h.trans (oV_add_one hn).symm)
private theorem oV_zero : oV (zV : V) = zV :=
  (oV_of_add_one zN zN (by rw [zaV (nV 1) (nVN 1), p2V_zero])).symm
private theorem oV_succ {n : V} (hn : NO E n) : oV (sV n) = aV (nV 1) (mV (nV 2) (oV n)) := by
  symm; apply oV_of_add_one (sVN hn) (aVN (nVN 1) (mVN (nVN 2) (oVN hn)))
  rw [aVc (nVN 1) _ (mVN (nVN 2) (oVN hn)), aVa (mVN (nVN 2) (oVN hn)) (nVN 1) (nV 1) (nVN 1),
    addV_numV 1 1]
  rw [show aV (mV (nV 2) (oV n)) (nV 2) = aV (mV (nV 2) (oV n)) (mV (nV 2) (nV 1)) by rw [mulV_one (nVN 2)],
    ← aVLd (nVN 2) (oVN hn) (nV 1) (nVN 1), oV_add_one hn, p2V_succ hn]
private theorem oV_add_p2V {n : V} (hn : NO E n) : aV (oV n) (p2V n) = oV (sV n) := by
  apply oV_of_add_one (sVN hn) (aVN (oVN hn) (p2VN hn))
  rw [aVc (oVN hn) (p2V n) (p2VN hn), aVa (p2VN hn) (oVN hn) (nV 1) (nVN 1),
    oV_add_one hn, ← two_mulV_eq_addV (p2VN hn), p2V_succ hn]
private theorem oV_succ_mul {n x : V} (hn : NO E n) (hx : NO E x) :
    aV (nV 1) (mV (nV 2) (aV (oV n) (mV (p2V n) x))) = aV (oV (sV n)) (mV (p2V (sV n)) x) := by
  rw [aVLd (nVN 2) (oVN hn) _ (mVN (p2VN hn) hx),
    ← aVa (nVN 1) (mVN (nVN 2) (oVN hn)) _ (mVN (nVN 2) (mVN (p2VN hn) hx)),
    ← oV_succ hn, ← mVa (nVN 2) (p2VN hn) hx, ← p2V_succ hn]
private theorem oV_shift_left {n x : V} (hn : NO E n) (hx : NO E x) :
    aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) x))) = aV (oV (sV n)) (mV (p2V (sV n)) x) := by
  rw [aVLd (p2VN hn) (nVN 1) _ (mVN (nVN 2) hx), mulV_one (p2VN hn),
    ← aVa (oVN hn) (p2VN hn) _ (mVN (p2VN hn) (mVN (nVN 2) hx)), oV_add_p2V hn,
    ← mVa (p2VN hn) (nVN 2) hx, mVc (p2VN hn) (nVN 2), ← p2V_succ hn]
private theorem oV_add {a b x : V} (ha : NO E a) (hb : NO E b) (hx : NO E x) :
    aV (oV a) (mV (p2V a) (aV (oV b) (mV (p2V b) x))) = aV (oV (aV a b)) (mV (p2V (aV a b)) x) := by
  have h1 : aV (oV a) (mV (p2V a) (oV b)) = oV (aV a b) := by
    apply oV_of_add_one (aVN ha hb) (aVN (oVN ha) (mVN (p2VN ha) (oVN hb)))
    rw [aVc (oVN ha) _ (mVN (p2VN ha) (oVN hb)), aVa (mVN (p2VN ha) (oVN hb)) (oVN ha) (nV 1) (nVN 1),
      oV_add_one ha]
    rw [show aV (mV (p2V a) (oV b)) (p2V a) = aV (mV (p2V a) (oV b)) (mV (p2V a) (nV 1)) by rw [mulV_one (p2VN ha)],
      ← aVLd (p2VN ha) (oVN hb) (nV 1) (nVN 1), oV_add_one hb, ← p2V_add ha b hb]
  rw [aVLd (p2VN ha) (oVN hb) _ (mVN (p2VN hb) hx),
    ← aVa (oVN ha) (mVN (p2VN ha) (oVN hb)) _ (mVN (p2VN ha) (mVN (p2VN hb) hx)),
    h1, ← mVa (p2VN ha) (p2VN hb) hx, ← p2V_add ha b hb]
private theorem oV_num : ∀ k : Nat, oV (nV k : V) = nV (2 ^ k - 1)
  | 0 => oV_zero
  | k + 1 => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    show oV (sV (nV k : V)) = nV (2 ^ (k + 1) - 1)
    rw [oV_succ (nVN k), oV_num k, mulV_numV, addV_numV]
    congr 1; rw [Nat.pow_succ]; omega
private theorem tailBitsV_zero : TailBitsV E (zV : V) (zV : V) := by
  obtain ⟨f, hfun, hf0, hfat⟩ := functionOn_singleton (zE) (sVS (zV : V)) (a := (zV : V))
  exact ⟨zN, zN, zV, nV 6, nV 8, nV 1, f, zE, nVnm 6, nVnm 8, sVS (zV : V), hfun, hf0, hf0,
    fun i x _ h => (hfat i x h).2 ▸ zN, fun i hi => False.elim (zE i hi)⟩
private theorem tailBitsV_succ {t r : V} (ht : TailBitsV E t r) :
    TailBitsV E (sV t) (aV (nV 6) (mV (nV 8) r)) := by
  rcases ht with ⟨htN, hrN, z, six, eight, dom, f, hz, h6, h8, hdom, hfun, hf0, hft, hnat, hstep⟩
  have hdomeq := suU hdom (sVS t); subst hdomeq
  have h6e := nmU h6 (nVnm 6); subst h6e
  have h8e := nmU h8 (nVnm 8); subst h8e
  obtain ⟨f', hfun', hfat'⟩ := functionOn_extend hfun (sVS (sV t)) (y := aV (nV 6) (mV (nV 8) r))
  refine ⟨sVN htN, aVN (nVN 6) (mVN (nVN 8) hrN), z, nV 6, nV 8, sV (sV t), f', hz, nVnm 6, nVnm 8,
    sVS (sV t), hfun', (hfat' z z).mpr (Or.inl hf0), (hfat' (sV t) _).mpr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
  · intro i x _ hix
    rcases (hfat' i x).mp hix with h0 | ⟨_, rfl⟩
    · rcases h0 with ⟨q, hqf, hq⟩
      obtain ⟨i', x', hi', hq'⟩ := hfun.2 q hqf
      obtain ⟨rfl, rfl⟩ := orderedPair_inj hq hq'
      exact hnat i x hi' ⟨q, hqf, hq⟩
    · exact aVN (nVN 6) (mVN (nVN 8) hrN)
  · intro i hi
    rcases (sVS t i).mp hi with hit | heq
    · obtain ⟨j, x, y, p, hij, hfx, hfy, hm, ha⟩ := hstep i hit
      exact ⟨j, x, y, p, hij, (hfat' i x).mpr (Or.inl hfx), (hfat' j y).mpr (Or.inl hfy), hm, ha⟩
    · subst heq
      exact ⟨sV i, r, aV (nV 6) (mV (nV 8) r), mV (nV 8) r, sVS i, (hfat' i r).mpr (Or.inl hft),
        (hfat' (sV i) _).mpr (Or.inr ⟨rfl, rfl⟩), mVS (nVN 8) hrN, aVS (nVN 6) (mVN (nVN 8) hrN)⟩
private theorem tailBitsV_exists : ∀ t, NO E t → ∃ r, TailBitsV E t r := by
  let body : Formula := .ex (fTailBitsV 1 0)
  have h := omInd 0 body (bound_fTailBitsV (by omega) (by omega)) (fun _ => Classical.choice hZFC.ne)
    (fun z hz => by
      have hzeq : z = zV := emU hz zE; subst hzeq
      exact ⟨zV, (eval_fTailBitsV _ _ _).mpr tailBitsV_zero⟩)
    (fun t t' _ htt' ⟨r, hr⟩ => by
      have ht' := suU htt' (sVS t); subst ht'
      exact ⟨aV (nV 6) (mV (nV 8) r), (eval_fTailBitsV _ _ _).mpr (tailBitsV_succ ((eval_fTailBitsV _ _ _).mp hr))⟩)
  intro t ht
  obtain ⟨r, hr⟩ := h t ht
  exact ⟨r, (eval_fTailBitsV _ _ _).mp hr⟩
private theorem tailBitsV_unique {t r₁ r₂ : V} (h1 : TailBitsV E t r₁) (h2 : TailBitsV E t r₂) : r₁ = r₂ := by
  rcases h1 with ⟨htN, _, z1, six1, eight1, dom1, f1, hz1, h61, h81, hdom1, hfun1, hf10, hf1t, _, hstep1⟩
  rcases h2 with ⟨_, _, z2, six2, eight2, dom2, f2, hz2, h62, h82, hdom2, hfun2, hf20, hf2t, _, hstep2⟩
  have := emU hz1 hz2; subst this
  have := nmU h61 h62; subst this
  have := nmU h81 h82; subst this
  let body : Formula := .imp (.mem 0 1) (.all (.all (.imp (fAt 5 2 1) (.imp (fAt 4 2 0) (.eq 1 0)))))
  let env : Nat → V := fun i => if i = 0 then dom1 else if i = 1 then f2 else f1
  have hB : Bound body 4 := ⟨⟨by omega, by omega⟩, ⟨bound_fAt (by omega) (by omega) (by omega),
    ⟨bound_fAt (by omega) (by omega) (by omega), ⟨by omega, by omega⟩⟩⟩⟩
  have hind := omInd 3 body hB env
    (fun z hz _ x y hfx hfy => by
      have hzeq' := emU hz hz1; subst hzeq'
      have hzd : E z dom1 := (hdom1 z).mpr (by rcases nat_zero_le hz t htN with rfl | hlt; exact Or.inr rfl; exact Or.inl hlt)
      have hzd2 : E z dom2 := (hdom2 z).mpr ((hdom1 z).mp hzd)
      exact (funAtU hfun1 hzd ((eval_fAt _ _ _ _).mp hfx) hf10).trans
        (funAtU hfun2 hzd2 ((eval_fAt _ _ _ _).mp hfy) hf20).symm)
    (fun i i' hi hii' ih hi'd x y hfx hfy => by
      have hi'd' : E i' dom1 := hi'd
      have hit : E i t := by
        rcases (hdom1 i').mp hi'd' with hi't | heq
        · exact nat_lt_trans t htN i i' ((hii' i).mpr (Or.inr rfl)) hi't
        · exact heq ▸ (hii' i).mpr (Or.inr rfl)
      obtain ⟨j1, x1, y1, p1, hij1, hfx1, hfy1, hm1, ha1⟩ := hstep1 i hit
      obtain ⟨j2, x2, y2, p2, hij2, hfx2, hfy2, hm2, ha2⟩ := hstep2 i hit
      rw [suU hij1 hii'] at hfy1
      rw [suU hij2 hii'] at hfy2
      have hid : E i dom1 := (hdom1 i).mpr (Or.inl hit)
      have hxeq : x1 = x2 := ih hid x1 x2 ((eval_fAt _ _ _ _).mpr hfx1) ((eval_fAt _ _ _ _).mpr hfx2)
      subst hxeq
      have hpeq : p1 = p2 := muU hm1 hm2; subst hpeq
      have hyeq : y1 = y2 := adU ha1 ha2
      have hxx : x = y1 := funAtU hfun1 hi'd' ((eval_fAt _ _ _ _).mp hfx) hfy1
      have hyy : y = y2 := funAtU hfun2 ((hdom2 i').mpr ((hdom1 i').mp hi'd')) ((eval_fAt _ _ _ _).mp hfy) hfy2
      exact hxx.trans (hyeq.trans hyy.symm))
  exact hind t htN ((hdom1 t).mpr (Or.inr rfl)) r₁ r₂ ((eval_fAt _ _ _ _).mpr hf1t) ((eval_fAt _ _ _ _).mpr hf2t)
open Classical in
private noncomputable def tBV (t : V) : V :=
  if h : NO E t then Classical.choose (tailBitsV_exists t h) else zV
private theorem tBVS {t : V} (ht : NO E t) : TailBitsV E t (tBV t) := by
  classical
  unfold tBV; rw [dif_pos ht]; exact Classical.choose_spec (tailBitsV_exists t ht)
private theorem tBVN {t : V} (ht : NO E t) : NO E (tBV t) := (tBVS ht).2.1
private theorem tBV_iff {t r : V} (ht : NO E t) : TailBitsV E t r ↔ r = tBV t :=
  ⟨fun h => tailBitsV_unique h (tBVS ht), fun h => h ▸ tBVS ht⟩
private theorem tBV_zero : tBV (zV : V) = zV := tailBitsV_unique (tBVS zN) tailBitsV_zero
private theorem tBV_succ {t : V} (ht : NO E t) : tBV (sV t) = aV (nV 6) (mV (nV 8) (tBV t)) :=
  tailBitsV_unique (tBVS (sVN ht)) (tailBitsV_succ (tBVS ht))
private noncomputable def rBlkV (v suf : V) : V :=
  mV (nV 2) (aV (oV (sV v)) (mV (p2V (sV v)) suf))
private theorem rBlkV_nat {v suf : V} (hv : NO E v) (hs : NO E suf) : NO E (rBlkV v suf) :=
  mVN (nVN 2) (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs))
private theorem rBlkV_spec {v suf : V} (hv : NO E v) (hs : NO E suf) : RegBlockV E v suf (rBlkV v suf) :=
  ⟨hv, hs, rBlkV_nat hv hs, sV v, oV (sV v), p2V (sV v), nV 2, mV (p2V (sV v)) suf,
    aV (oV (sV v)) (mV (p2V (sV v)) suf), sVS v, oVS (sVN hv), p2VS (sVN hv), nVnm 2,
    mVS (p2VN (sVN hv)) hs, aVS (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs),
    mVS (nVN 2) (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs))⟩
private theorem rBlkV_unique {v suf r : V} (h : RegBlockV E v suf r) : r = rBlkV v suf := by
  rcases h with ⟨hv, hs, _, vs, o, p, two, prod, sum, hvs, ho, hp, h2, hm1, ha, hm2⟩
  have := suU hvs (sVS v); subst this
  have := (oV_iff (sVN hv)).mp ho; subst this
  have := (p2V_iff (sVN hv)).mp hp; subst this
  have := nmU h2 (nVnm 2); subst this
  have := (mIff (p2VN (sVN hv)) hs).mp hm1; subst this
  have := (aIff (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs)).mp ha; subst this
  exact (mIff (nVN 2) (aVN (oVN (sVN hv)) (mVN (p2VN (sVN hv)) hs))).mp hm2
private theorem tBV_succ_eq_rBlk {t : V} (ht : NO E t) : tBV (sV t) = rBlkV (nV 1) (tBV t) := by
  unfold rBlkV
  have ho2 : oV (sV (nV 1 : V)) = nV 3 := oV_num 2
  have hp2 : p2V (sV (nV 1 : V)) = nV 4 := p2V_num 2
  rw [tBV_succ ht, ho2, hp2, aVLd (nVN 2) (nVN 3) _ (mVN (nVN 4) (tBVN ht)),
    mulV_numV 2 3, ← mVa (nVN 2) (nVN 4) (tBVN ht), mulV_numV 2 4]
private theorem numericConfCode_exists {q l r : V} (hq : NO E q) (hl : NO E l) (hr : NO E r) :
    ∃ c, NumericConfCode E ⟨q, l, r⟩ c := by
  obtain ⟨lr, hlr⟩ := cEx hl hr
  obtain ⟨c, hc⟩ := cEx hq hlr.2.2.1
  exact ⟨c, lr, hlr, hc⟩
private theorem numericConfCode_unique {s : Conf V} {c₁ c₂ : V}
    (h1 : NumericConfCode E s c₁) (h2 : NumericConfCode E s c₂) : c₁ = c₂ := by
  rcases h1 with ⟨lr1, ha1, hb1⟩
  rcases h2 with ⟨lr2, ha2, hb2⟩
  have := cUnq ha1 ha2; subst this
  exact cUnq hb1 hb2
private theorem numericConfCode_nat {s : Conf V} {c : V} (h : NumericConfCode E s c) :
    NO E s.q ∧ NO E s.left ∧ NO E s.right ∧ NO E c := by
  rcases h with ⟨lr, h1, h2⟩
  exact ⟨h2.1, h1.1, h1.2.1, h2.2.2.1⟩
private def SafeReachV (q : Nat) (l r : V) (q' : Nat) (l' r' : V) : Prop :=
  NO E l → NO E r →
  ∀ c, NumericConfCode E ⟨nV q, l, r⟩ c →
    ∃ c', NumericConfCode E ⟨nV q', l', r'⟩ c' ∧ InternalReach E c c'
private theorem SafeReachV.refl (q : Nat) (l r : V) : SafeReachV q l r q l r :=
  fun _ _ c hc => ⟨c, hc, internalReach_refl (numericConfCode_nat hc).2.2.2⟩
private theorem SafeReachV.trans {q1 q2 q3 : Nat} {l1 r1 l2 r2 l3 r3 : V}
    (h12 : SafeReachV q1 l1 r1 q2 l2 r2) (h23 : SafeReachV q2 l2 r2 q3 l3 r3) :
    SafeReachV q1 l1 r1 q3 l3 r3 := by
  intro hl1 hr1 c1 hc1
  obtain ⟨c2, hc2, hr12⟩ := h12 hl1 hr1 c1 hc1
  have hn2 := numericConfCode_nat hc2
  obtain ⟨c3, hc3, hr23⟩ := h23 hn2.2.1 hn2.2.2.1 c2 hc2
  exact ⟨c3, hc3, internalReach_trans hr12 hr23⟩
private def fSafeReachV (q q' il ir il' ir' : Nat) : Formula :=
  .ex (.ex (.ex (.ex
    (.and (fNumeralBin q 3) (.and (fNumeralBin q' 2)
      (.and (fConfCode 3 (il + 4) (ir + 4) 1)
        (.and (fConfCode 2 (il' + 4) (ir' + 4) 0) (fInternalReach 1 0))))))))
private theorem bound_fSafeReachV (q q' : Nat) {il ir il' ir' n : Nat}
    (h1 : il < n) (h2 : ir < n) (h3 : il' < n) (h4 : ir' < n) :
    Bound (fSafeReachV q q' il ir il' ir') n :=
  ⟨bound_fNumeralBin q 3 _ (by omega), ⟨bound_fNumeralBin q' 2 _ (by omega),
    ⟨bound_fConfCode (by omega) (by omega) (by omega) (by omega),
      ⟨bound_fConfCode (by omega) (by omega) (by omega) (by omega),
        bound_fInternalReach (by omega) (by omega)⟩⟩⟩⟩
private theorem eval_fSafeReachV_mp {q q' il ir il' ir' : Nat} {s : Nat → V}
    (h : eval E (fSafeReachV q q' il ir il' ir') s) :
    SafeReachV q (s il) (s ir) q' (s il') (s ir') := by
  rcases h with ⟨qv, q'v, c, c', hq, hq', hc, hc', hir⟩
  intro _ _ c0 hc0
  have hqe := nmU ((efNB q _ _).mp hq) (nVnm q); subst hqe
  have hq'e := nmU ((efNB q' _ _).mp hq') (nVnm q'); subst hq'e
  have hc1 := (eval_fConfCode _ _ _ _ _).mp hc
  have hc2 := (eval_fConfCode _ _ _ _ _).mp hc'
  have hce : c0 = c := numericConfCode_unique hc0 hc1; subst hce
  exact ⟨c', hc2, (eval_fInternalReach _ _ _).mp hir⟩
private theorem eval_fSafeReachV_mpr {q q' il ir il' ir' : Nat} {s : Nat → V}
    (hl : NO E (s il)) (hr : NO E (s ir))
    (hsr : SafeReachV q (s il) (s ir) q' (s il') (s ir')) :
    eval E (fSafeReachV q q' il ir il' ir') s := by
  obtain ⟨c, hc⟩ := numericConfCode_exists (nVN q) hl hr
  obtain ⟨c', hc', hir⟩ := hsr hl hr c hc
  exact ⟨nV q, nV q', c, c', (efNB q _ _).mpr (nVnm q), (efNB q' _ _).mpr (nVnm q'),
    (eval_fConfCode _ _ _ _ _).mpr hc, (eval_fConfCode _ _ _ _ _).mpr hc',
    (eval_fInternalReach _ _ _).mpr hir⟩
attribute [irreducible] fSafeReachV
private def beqOptTrans : Option (Bool × Bool × Nat) → Option (Bool × Bool × Nat) → Bool
  | none, none => true
  | some (w1, d1, n1), some (w2, d2, n2) => w1 == w2 && d1 == d2 && Nat.beq n1 n2
  | _, _ => false
private theorem beqOptTrans_sound : ∀ a b, beqOptTrans a b = true → a = b
  | none, none, _ => rfl
  | none, some _, h => by simp [beqOptTrans] at h
  | some _, none, h => by simp [beqOptTrans] at h
  | some (w1, d1, n1), some (w2, d2, n2), h => by
    simp only [beqOptTrans, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, hn⟩
    rw [Nat.eq_of_beq_eq_true hn]
private def allRowsMatch : Nat → Bool
  | 0 => true
  | n + 1 =>
    let a := fastRow n
    let b := literalRows.getD n (none, none)
    beqOptTrans a.1 b.1 && beqOptTrans a.2 b.2 && allRowsMatch n
private theorem allRowsMatch_ok : allRowsMatch 207 = true := by decide
private theorem allRowsMatch_sound : ∀ n, allRowsMatch n = true →
    ∀ q, q < n → fastRow q = literalRows.getD q (none, none)
  | 0, _, _, hq => by omega
  | n + 1, h, q, hq => by
    unfold allRowsMatch at h; dsimp only at h
    rcases Bool.and_eq_true_iff.mp h with ⟨h12, hrest⟩
    rcases Bool.and_eq_true_iff.mp h12 with ⟨h1, h2⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
    · exact allRowsMatch_sound n hrest q hlt
    · exact Prod.ext (beqOptTrans_sound _ _ h1) (beqOptTrans_sound _ _ h2)
private theorem fastRow_eq_literal {q : Nat} (hq : q < 207) :
    fastRow q = literalRows.getD q (none, none) :=
  allRowsMatch_sound 207 allRowsMatch_ok q hq
private noncomputable def bitVal (b : Bool) (x : V) : V :=
  if b then aV (nV 1) (mV (nV 2) x) else mV (nV 2) x
private theorem bvT (x : V) : bitVal true x = aV (nV 1) (mV (nV 2) x) := rfl
private theorem bvF (x : V) : bitVal false x = mV (nV 2) x := rfl
private theorem bitVal_nat (b : Bool) {x : V} (hx : NO E x) : NO E (bitVal b x) := by
  cases b with
  | false => exact mVN (nVN 2) hx
  | true => exact aVN (nVN 1) (mVN (nVN 2) hx)
private theorem bitVal_spec (b : Bool) {x : V} (hx : NO E x) : BitCons E b x (bitVal b x) := by
  cases b with
  | false =>
    refine ⟨zV, nV 2, mV (nV 2) x, zE, nVnm 2, mVS (nVN 2) hx, ?_⟩
    have := aVS zN (mVN (nVN 2) hx)
    rwa [zaV _ (mVN (nVN 2) hx)] at this
  | true =>
    exact ⟨nV 1, nV 2, mV (nV 2) x, nVnm 1, nVnm 2, mVS (nVN 2) hx, aVS (nVN 1) (mVN (nVN 2) hx)⟩
private theorem step_one_R {q next : Nat} {read w : Bool} (hq : q < 207)
    (hrow : (if read then (fastRow q).2 else (fastRow q).1) = some (w, true, next))
    (left suf : V) (hsuf : NO E suf) :
    SafeReachV q left (bitVal read suf) next (bitVal w left) suf := by
  intro hl hr c hc
  obtain ⟨c', hc'⟩ := numericConfCode_exists (nVN next) (bitVal_nat w hl) hsuf
  have hstep : NumericStep E c c' := by
    refine ⟨⟨nV q, left, bitVal read suf⟩, ⟨nV next, bitVal w left, suf⟩, hc, hc',
      ⟨nVN q, hl, hr⟩, ⟨nVN next, bitVal_nat w hl, hsuf⟩, ⟨q, hq⟩, nVnm q,
      read, w, true, next, ?_, suf, bitVal_spec read hsuf, nVnm next, bitVal_spec w hl, rfl⟩
    rw [← fastRow_eq_literal hq]; exact hrow
  exact ⟨c', hc', internalReach_one hstep⟩
private theorem step_one_L {q next : Nat} {read w b : Bool} (hq : q < 207)
    (hrow : (if read then (fastRow q).2 else (fastRow q).1) = some (w, false, next))
    (l' suf : V) (hl' : NO E l') (hsuf : NO E suf) :
    SafeReachV q (bitVal b l') (bitVal read suf) next l' (bitVal b (bitVal w suf)) := by
  intro hl hr c hc
  have hr' : NO E (bitVal b (bitVal w suf)) := bitVal_nat b (bitVal_nat w hsuf)
  obtain ⟨c', hc'⟩ := numericConfCode_exists (nVN next) hl' hr'
  have hstep : NumericStep E c c' := by
    refine ⟨⟨nV q, bitVal b l', bitVal read suf⟩, ⟨nV next, l', bitVal b (bitVal w suf)⟩, hc, hc',
      ⟨nVN q, hl, hr⟩, ⟨nVN next, hl', hr'⟩, ⟨q, hq⟩, nVnm q,
      read, w, false, next, ?_, suf, bitVal_spec read hsuf, nVnm next,
      l', b, bitVal w suf, bitVal_spec b hl', rfl, bitVal_spec w hsuf, bitVal_spec b (bitVal_nat w hsuf)⟩
    rw [← fastRow_eq_literal hq]; exact hrow
  exact ⟨c', hc', internalReach_one hstep⟩
private theorem step0R {q next : Nat} {w : Bool} (hq : q < 207)
    (hrow : (fastRow q).1 = some (w, true, next)) (left suf : V) (hsuf : NO E suf) :
    SafeReachV q left (mV (nV 2) suf) next (bitVal w left) suf :=
  step_one_R (read := false) hq hrow left suf hsuf
private theorem step1R {q next : Nat} {w : Bool} (hq : q < 207)
    (hrow : (fastRow q).2 = some (w, true, next)) (left suf : V) (hsuf : NO E suf) :
    SafeReachV q left (aV (nV 1) (mV (nV 2) suf)) next (bitVal w left) suf :=
  step_one_R (read := true) hq hrow left suf hsuf
private theorem step0L {q next : Nat} {w b : Bool} (hq : q < 207)
    (hrow : (fastRow q).1 = some (w, false, next)) (l' suf : V) (hl' : NO E l') (hsuf : NO E suf) :
    SafeReachV q (bitVal b l') (mV (nV 2) suf) next l' (bitVal b (bitVal w suf)) :=
  step_one_L (read := false) hq hrow l' suf hl' hsuf
private theorem step1L {q next : Nat} {w b : Bool} (hq : q < 207)
    (hrow : (fastRow q).2 = some (w, false, next)) (l' suf : V) (hl' : NO E l') (hsuf : NO E suf) :
    SafeReachV q (bitVal b l') (aV (nV 1) (mV (nV 2) suf)) next l' (bitVal b (bitVal w suf)) :=
  step_one_L (read := true) hq hrow l' suf hl' hsuf
private theorem scan_right_ones_keep (q : Nat) (hq : q < 207)
    (hrow : (fastRow q).2 = some (true, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (aV (oV n) (mV (p2V n) suf)) q (aV (oV n) (mV (p2V n) left)) suf := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all (.all (.all (.all
        (.imp (fOnes 8 5) (.imp (fPow2 8 4) (.imp (fMul 4 6 3) (.imp (fAdd 5 3 2)
          (.imp (fMul 4 7 1) (.imp (fAdd 5 1 0) (fSafeReachV q q 7 2 0 6))))))))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
          ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
            bound_fSafeReachV q q (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz left suf hl hs o p ps rs pl rl ho hp hps hrs hpl hrl => by
      have hzeq := emU hz zE; subst hzeq
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff zN).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff zN).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN zN) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hrse := (aIff (oVN zN) (mVN (p2VN zN) hs')).mp ((efA _ _ _ _).mp hrs); subst hrse
      have hple := (mIff (p2VN zN) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hrle := (aIff (oVN zN) (mVN (p2VN zN) hl')).mp ((efA _ _ _ _).mp hrl); subst hrle
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact aVN (oVN zN) (mVN (p2VN zN) hs')
      dsimp only [pushValue]
      rw [oV_zero, p2V_zero, one_mulV hs', zaV suf hs', one_mulV hl', zaV left hl']
      exact SafeReachV.refl q left suf)
    (fun n n' hn hnn' ih left suf hl hs o p ps rs pl rl ho hp hps hrs hpl hrl => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff (sVN hn)).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff (sVN hn)).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN (sVN hn)) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hrse := (aIff (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hs')).mp ((efA _ _ _ _).mp hrs); subst hrse
      have hple := (mIff (p2VN (sVN hn)) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hrle := (aIff (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hl')).mp ((efA _ _ _ _).mp hrl); subst hrle
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hs')
      dsimp only [pushValue]
      have hstep := step1R hq hrow left (aV (oV n) (mV (p2V n) suf)) (aVN (oVN hn) (mVN (p2VN hn) hs'))
      simp only [bitVal, ↓reduceIte] at hstep
      rw [oV_succ_mul hn hs'] at hstep
      have hleft' := aVN (nVN 1) (mVN (nVN 2) hl')
      have hih := eval_fSafeReachV_mp
        (ih (aV (nV 1) (mV (nV 2) left)) suf ((efNO _ _).mpr hleft') ((efNO _ _).mpr hs')
          (oV n) (p2V n) (mV (p2V n) suf) (aV (oV n) (mV (p2V n) suf))
          (mV (p2V n) (aV (nV 1) (mV (nV 2) left))) (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) left))))
          ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hs'))
          ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hs')))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hleft'))
          ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hleft'))))
      dsimp only [pushValue] at hih
      rw [oV_shift_left hn hl'] at hih
      exact hstep.trans hih)
  intro n hn left suf hl hs
  have hr := hind n hn left suf ((efNO _ _).mpr hl) ((efNO _ _).mpr hs)
    (oV n) (p2V n) (mV (p2V n) suf) (aV (oV n) (mV (p2V n) suf))
    (mV (p2V n) left) (aV (oV n) (mV (p2V n) left))
    ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hs))
    ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hs)))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hl))
    ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hl)))
  exact eval_fSafeReachV_mp hr
private theorem scan_right_ones_erase (q : Nat) (hq : q < 207)
    (hrow : (fastRow q).2 = some (false, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (aV (oV n) (mV (p2V n) suf)) q (mV (p2V n) left) suf := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all (.all (.all
        (.imp (fOnes 7 4) (.imp (fPow2 7 3) (.imp (fMul 3 5 2) (.imp (fAdd 4 2 1)
          (.imp (fMul 3 6 0) (fSafeReachV q q 6 1 0 5))))))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
          ⟨bfM (by omega) (by omega) (by omega),
            bound_fSafeReachV q q (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz left suf hl hs o p ps rs pl ho hp hps hrs hpl => by
      have hzeq := emU hz zE; subst hzeq
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff zN).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff zN).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN zN) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hrse := (aIff (oVN zN) (mVN (p2VN zN) hs')).mp ((efA _ _ _ _).mp hrs); subst hrse
      have hple := (mIff (p2VN zN) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact aVN (oVN zN) (mVN (p2VN zN) hs')
      dsimp only [pushValue]
      rw [oV_zero, p2V_zero, one_mulV hs', zaV suf hs', one_mulV hl']
      exact SafeReachV.refl q left suf)
    (fun n n' hn hnn' ih left suf hl hs o p ps rs pl ho hp hps hrs hpl => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff (sVN hn)).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff (sVN hn)).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN (sVN hn)) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hrse := (aIff (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hs')).mp ((efA _ _ _ _).mp hrs); subst hrse
      have hple := (mIff (p2VN (sVN hn)) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hs')
      dsimp only [pushValue]
      have hstep := step1R hq hrow left (aV (oV n) (mV (p2V n) suf)) (aVN (oVN hn) (mVN (p2VN hn) hs'))
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at hstep
      rw [oV_succ_mul hn hs'] at hstep
      have hleft' := mVN (nVN 2) hl'
      have hih := eval_fSafeReachV_mp
        (ih (mV (nV 2) left) suf ((efNO _ _).mpr hleft') ((efNO _ _).mpr hs')
          (oV n) (p2V n) (mV (p2V n) suf) (aV (oV n) (mV (p2V n) suf)) (mV (p2V n) (mV (nV 2) left))
          ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hs'))
          ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hs')))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hleft')))
      dsimp only [pushValue] at hih
      rw [← mVa (p2VN hn) (nVN 2) hl', mVc (p2VN hn) (nVN 2), ← p2V_succ hn] at hih
      exact hstep.trans hih)
  intro n hn left suf hl hs
  have hr := hind n hn left suf ((efNO _ _).mpr hl) ((efNO _ _).mpr hs)
    (oV n) (p2V n) (mV (p2V n) suf) (aV (oV n) (mV (p2V n) suf)) (mV (p2V n) left)
    ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hs))
    ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hs)))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hl))
  exact eval_fSafeReachV_mp hr
private theorem scan_right_zeros_fill (q : Nat) (hq : q < 207)
    (hrow : (fastRow q).1 = some (true, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (mV (p2V n) suf) q (aV (oV n) (mV (p2V n) left)) suf := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all (.all (.all
        (.imp (fOnes 7 4) (.imp (fPow2 7 3) (.imp (fMul 3 5 2) (.imp (fMul 3 6 1)
          (.imp (fAdd 4 1 0) (fSafeReachV q q 6 2 0 5))))))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
          ⟨bfA (by omega) (by omega) (by omega),
            bound_fSafeReachV q q (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz left suf hl hs o p ps pl rl ho hp hps hpl hrl => by
      have hzeq := emU hz zE; subst hzeq
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff zN).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff zN).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN zN) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hple := (mIff (p2VN zN) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hrle := (aIff (oVN zN) (mVN (p2VN zN) hl')).mp ((efA _ _ _ _).mp hrl); subst hrle
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact mVN (p2VN zN) hs'
      dsimp only [pushValue]
      rw [oV_zero, p2V_zero, one_mulV hs', one_mulV hl', zaV left hl']
      exact SafeReachV.refl q left suf)
    (fun n n' hn hnn' ih left suf hl hs o p ps pl rl ho hp hps hpl hrl => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff (sVN hn)).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff (sVN hn)).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN (sVN hn)) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hple := (mIff (p2VN (sVN hn)) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hrle := (aIff (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hl')).mp ((efA _ _ _ _).mp hrl); subst hrle
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact mVN (p2VN (sVN hn)) hs'
      dsimp only [pushValue]
      have hstep := step0R hq hrow left (mV (p2V n) suf) (mVN (p2VN hn) hs')
      simp only [bitVal, ↓reduceIte] at hstep
      rw [← mVa (nVN 2) (p2VN hn) hs', ← p2V_succ hn] at hstep
      have hleft' := aVN (nVN 1) (mVN (nVN 2) hl')
      have hih := eval_fSafeReachV_mp
        (ih (aV (nV 1) (mV (nV 2) left)) suf ((efNO _ _).mpr hleft') ((efNO _ _).mpr hs')
          (oV n) (p2V n) (mV (p2V n) suf) (mV (p2V n) (aV (nV 1) (mV (nV 2) left)))
          (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) left))))
          ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hs'))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hleft'))
          ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hleft'))))
      dsimp only [pushValue] at hih
      rw [oV_shift_left hn hl'] at hih
      exact hstep.trans hih)
  intro n hn left suf hl hs
  have hr := hind n hn left suf ((efNO _ _).mpr hl) ((efNO _ _).mpr hs)
    (oV n) (p2V n) (mV (p2V n) suf) (mV (p2V n) left) (aV (oV n) (mV (p2V n) left))
    ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hs))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hl))
    ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hl)))
  exact eval_fSafeReachV_mp hr
private theorem scan_right_zeros_keep (q : Nat) (hq : q < 207)
    (hrow : (fastRow q).1 = some (false, true, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q left (mV (p2V n) suf) q (mV (p2V n) left) suf := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all
        (.imp (fPow2 5 2) (.imp (fMul 2 3 1) (.imp (fMul 2 4 0) (fSafeReachV q q 4 1 0 3))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fPow2 (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), bound_fSafeReachV q q (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz left suf hl hs p ps pl hp hps hpl => by
      have hzeq := emU hz zE; subst hzeq
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hpe := (p2V_iff zN).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN zN) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hple := (mIff (p2VN zN) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact mVN (p2VN zN) hs'
      dsimp only [pushValue]; rw [p2V_zero, one_mulV hs', one_mulV hl']; exact SafeReachV.refl q left suf)
    (fun n n' hn hnn' ih left suf hl hs p ps pl hp hps hpl => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hpe := (p2V_iff (sVN hn)).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hpse := (mIff (p2VN (sVN hn)) hs').mp ((efM _ _ _ _).mp hps); subst hpse
      have hple := (mIff (p2VN (sVN hn)) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      apply eval_fSafeReachV_mpr
      · exact hl'
      · exact mVN (p2VN (sVN hn)) hs'
      dsimp only [pushValue]
      have hstep := step0R hq hrow left (mV (p2V n) suf) (mVN (p2VN hn) hs')
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at hstep
      rw [← mVa (nVN 2) (p2VN hn) hs', ← p2V_succ hn] at hstep
      have hleft' := mVN (nVN 2) hl'
      have hih := eval_fSafeReachV_mp
        (ih (mV (nV 2) left) suf ((efNO _ _).mpr hleft') ((efNO _ _).mpr hs')
          (p2V n) (mV (p2V n) suf) (mV (p2V n) (mV (nV 2) left))
          ((eval_fPow2 _ _ _).mpr (p2VS hn)) ((efM _ _ _ _).mpr (mVS (p2VN hn) hs'))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hleft')))
      dsimp only [pushValue] at hih
      rw [← mVa (p2VN hn) (nVN 2) hl', mVc (p2VN hn) (nVN 2), ← p2V_succ hn] at hih
      exact hstep.trans hih)
  intro n hn left suf hl hs
  have hr := hind n hn left suf ((efNO _ _).mpr hl) ((efNO _ _).mpr hs)
    (p2V n) (mV (p2V n) suf) (mV (p2V n) left)
    ((eval_fPow2 _ _ _).mpr (p2VS hn)) ((efM _ _ _ _).mpr (mVS (p2VN hn) hs))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hl))
  exact eval_fSafeReachV_mp hr
private theorem scan_left_ones (q : Nat) (hq : q < 207)
    (hrow : (fastRow q).2 = some (true, false, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q (aV (oV n) (mV (p2V n) left)) (aV (nV 1) (mV (nV 2) suf))
                 q left (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) suf)))) := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all (.all (.all (.all (.all
        (.imp (fOnes 9 6) (.imp (fPow2 9 5) (.imp (fMul 5 8 4) (.imp (fAdd 6 4 3)
          (.imp (fBitCons true 7 2) (.imp (fMul 5 2 1) (.imp (fAdd 6 1 0) (fSafeReachV q q 3 2 8 0))))))))))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
          ⟨bound_fBitCons true (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
            ⟨bfA (by omega) (by omega) (by omega), bound_fSafeReachV q q (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz left suf hl hs o p pl rl s1 ps1 rs1 ho hp hpl hrl hs1 hps1 hrs1 => by
      have hzeq := emU hz zE; subst hzeq
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff zN).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff zN).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hple := (mIff (p2VN zN) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hrle := (aIff (oVN zN) (mVN (p2VN zN) hl')).mp ((efA _ _ _ _).mp hrl); subst hrle
      have hs1e : s1 = aV (nV 1) (mV (nV 2) suf) := by
        rcases (eval_fBitCons true _ _ _).mp hs1 with ⟨b, two, tw, hb, h2, hm, ha⟩
        have := nmU hb (nVnm 1); subst this
        have := nmU h2 (nVnm 2); subst this
        have := (mIff (nVN 2) hs').mp hm; subst this
        exact (aIff (nVN 1) (mVN (nVN 2) hs')).mp ha
      subst hs1e
      have hs1N := aVN (nVN 1) (mVN (nVN 2) hs')
      have hps1e := (mIff (p2VN zN) hs1N).mp ((efM _ _ _ _).mp hps1); subst hps1e
      have hrs1e := (aIff (oVN zN) (mVN (p2VN zN) hs1N)).mp ((efA _ _ _ _).mp hrs1); subst hrs1e
      apply eval_fSafeReachV_mpr
      · exact aVN (oVN zN) (mVN (p2VN zN) hl')
      · exact hs1N
      dsimp only [pushValue]
      rw [oV_zero, p2V_zero, one_mulV hl', zaV left hl', one_mulV hs1N, zaV _ hs1N]
      exact SafeReachV.refl q left _)
    (fun n n' hn hnn' ih left suf hl hs o p pl rl s1 ps1 rs1 ho hp hpl hrl hs1 hps1 hrs1 => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hoe := (oV_iff (sVN hn)).mp ((eval_fOnes _ _ _).mp ho); subst hoe
      have hpe := (p2V_iff (sVN hn)).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hple := (mIff (p2VN (sVN hn)) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hrle := (aIff (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hl')).mp ((efA _ _ _ _).mp hrl); subst hrle
      have hs1e : s1 = aV (nV 1) (mV (nV 2) suf) := by
        rcases (eval_fBitCons true _ _ _).mp hs1 with ⟨b, two, tw, hb, h2, hm, ha⟩
        have := nmU hb (nVnm 1); subst this
        have := nmU h2 (nVnm 2); subst this
        have := (mIff (nVN 2) hs').mp hm; subst this
        exact (aIff (nVN 1) (mVN (nVN 2) hs')).mp ha
      subst hs1e
      have hs1N := aVN (nVN 1) (mVN (nVN 2) hs')
      have hps1e := (mIff (p2VN (sVN hn)) hs1N).mp ((efM _ _ _ _).mp hps1); subst hps1e
      have hrs1e := (aIff (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hs1N)).mp ((efA _ _ _ _).mp hrs1); subst hrs1e
      apply eval_fSafeReachV_mpr
      · exact aVN (oVN (sVN hn)) (mVN (p2VN (sVN hn)) hl')
      · exact hs1N
      dsimp only [pushValue]
      have hstep := step1L (b := true) hq hrow (aV (oV n) (mV (p2V n) left)) suf (aVN (oVN hn) (mVN (p2VN hn) hl')) hs'
      simp only [bitVal, ↓reduceIte] at hstep
      rw [oV_succ_mul hn hl'] at hstep
      have hih := eval_fSafeReachV_mp
        (ih left (aV (nV 1) (mV (nV 2) suf)) ((efNO _ _).mpr hl') ((efNO _ _).mpr hs1N)
          (oV n) (p2V n) (mV (p2V n) left) (aV (oV n) (mV (p2V n) left))
          (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))
          (mV (p2V n) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf)))))
          (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) suf))))))
          ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) hl'))
          ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hl')))
          ((eval_fBitCons true _ _ _).mpr (bitVal_spec true hs1N))
          ((efM _ _ _ _).mpr (mVS (p2VN hn) (aVN (nVN 1) (mVN (nVN 2) hs1N))))
          ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) (aVN (nVN 1) (mVN (nVN 2) hs1N))))))
      dsimp only [pushValue] at hih
      rw [oV_shift_left hn hs1N] at hih
      exact hstep.trans hih)
  intro n hn left suf hl hs
  have hs1N := aVN (nVN 1) (mVN (nVN 2) hs)
  have hr := hind n hn left suf ((efNO _ _).mpr hl) ((efNO _ _).mpr hs)
    (oV n) (p2V n) (mV (p2V n) left) (aV (oV n) (mV (p2V n) left))
    (aV (nV 1) (mV (nV 2) suf)) (mV (p2V n) (aV (nV 1) (mV (nV 2) suf)))
    (aV (oV n) (mV (p2V n) (aV (nV 1) (mV (nV 2) suf))))
    ((eval_fOnes _ _ _).mpr (oVS hn)) ((eval_fPow2 _ _ _).mpr (p2VS hn))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hl))
    ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hl)))
    ((eval_fBitCons true _ _ _).mpr (bitVal_spec true hs))
    ((efM _ _ _ _).mpr (mVS (p2VN hn) hs1N))
    ((efA _ _ _ _).mpr (aVS (oVN hn) (mVN (p2VN hn) hs1N)))
  exact eval_fSafeReachV_mp hr
private theorem scan_left_zeros (q : Nat) (hq : q < 207)
    (hrow : (fastRow q).1 = some (false, false, q)) :
    ∀ n, NO E n → ∀ left suf, NO E left → NO E suf →
      SafeReachV q (mV (p2V n) left) (mV (nV 2) suf) q left (mV (p2V (sV n)) suf) := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all (.all (.all (.all
        (.imp (fPow2 8 5) (.imp (fSucc 8 4) (.imp (fPow2 4 3)
          (.imp (fMul 5 7 2) (.imp (fBitCons false 6 1) (.imp (fMul 3 6 0) (fSafeReachV q q 2 1 7 0))))))))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fPow2 (by omega) (by omega), ⟨bfS (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bound_fBitCons false (by omega) (by omega),
          ⟨bfM (by omega) (by omega) (by omega), bound_fSafeReachV q q (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz left suf hl hs p sn psn pl s0 psns hp hsn hpsn hpl hs0 hpsns => by
      have hzeq := emU hz zE; subst hzeq
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hpe := (p2V_iff zN).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hsne := suU ((efS _ _ _).mp hsn) (sVS (zV : V)); subst hsne
      have hpsne := (p2V_iff (sVN (zN : NO E (zV : V)))).mp ((eval_fPow2 _ _ _).mp hpsn); subst hpsne
      have hple := (mIff (p2VN zN) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hs0e : s0 = mV (nV 2) suf := by
        rcases (eval_fBitCons false _ _ _).mp hs0 with ⟨b, two, tw, hb, h2, hm, ha⟩
        have := nmU hb zE; subst this
        have := nmU h2 (nVnm 2); subst this
        have := (mIff (nVN 2) hs').mp hm; subst this
        have := (aIff zN (mVN (nVN 2) hs')).mp ha
        rwa [zaV _ (mVN (nVN 2) hs')] at this
      subst hs0e
      have hpsnse := (mIff (p2VN (sVN zN)) hs').mp ((efM _ _ _ _).mp hpsns); subst hpsnse
      apply eval_fSafeReachV_mpr
      · exact mVN (p2VN zN) hl'
      · exact mVN (nVN 2) hs'
      dsimp only [pushValue]
      rw [p2V_succ zN, p2V_zero, one_mulV hl', mulV_one (nVN 2)]
      exact SafeReachV.refl q left _)
    (fun n n' hn hnn' ih left suf hl hs p sn psn pl s0 psns hp hsn hpsn hpl hs0 hpsns => by
      have hn' := suU hnn' (sVS n); subst hn'
      have hl' : NO E left := (efNO _ _).mp hl; have hs' : NO E suf := (efNO _ _).mp hs
      have hpe := (p2V_iff (sVN hn)).mp ((eval_fPow2 _ _ _).mp hp); subst hpe
      have hsne := suU ((efS _ _ _).mp hsn) (sVS (sV n)); subst hsne
      have hpsne := (p2V_iff (sVN (sVN hn))).mp ((eval_fPow2 _ _ _).mp hpsn); subst hpsne
      have hple := (mIff (p2VN (sVN hn)) hl').mp ((efM _ _ _ _).mp hpl); subst hple
      have hs0e : s0 = mV (nV 2) suf := by
        rcases (eval_fBitCons false _ _ _).mp hs0 with ⟨b, two, tw, hb, h2, hm, ha⟩
        have := nmU hb zE; subst this
        have := nmU h2 (nVnm 2); subst this
        have := (mIff (nVN 2) hs').mp hm; subst this
        have := (aIff zN (mVN (nVN 2) hs')).mp ha
        rwa [zaV _ (mVN (nVN 2) hs')] at this
      subst hs0e
      have hpsnse := (mIff (p2VN (sVN (sVN hn))) hs').mp ((efM _ _ _ _).mp hpsns); subst hpsnse
      apply eval_fSafeReachV_mpr
      · exact mVN (p2VN (sVN hn)) hl'
      · exact mVN (nVN 2) hs'
      dsimp only [pushValue]
      have hstep := step0L (b := false) hq hrow (mV (p2V n) left) suf (mVN (p2VN hn) hl') hs'
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at hstep
      rw [← mVa (nVN 2) (p2VN hn) hl', ← p2V_succ hn] at hstep
      have hs2N := mVN (nVN 2) hs'
      have hih := eval_fSafeReachV_mp
        (ih left (mV (nV 2) suf) ((efNO _ _).mpr hl') ((efNO _ _).mpr hs2N)
          (p2V n) (sV n) (p2V (sV n)) (mV (p2V n) left) (mV (nV 2) (mV (nV 2) suf)) (mV (p2V (sV n)) (mV (nV 2) suf))
          ((eval_fPow2 _ _ _).mpr (p2VS hn)) ((efS _ _ _).mpr (sVS n))
          ((eval_fPow2 _ _ _).mpr (p2VS (sVN hn))) ((efM _ _ _ _).mpr (mVS (p2VN hn) hl'))
          ((eval_fBitCons false _ _ _).mpr (bitVal_spec false hs2N))
          ((efM _ _ _ _).mpr (mVS (p2VN (sVN hn)) hs2N)))
      dsimp only [pushValue] at hih
      rw [← mVa (p2VN (sVN hn)) (nVN 2) hs', mVc (p2VN (sVN hn)) (nVN 2), ← p2V_succ (sVN hn)] at hih
      exact hstep.trans hih)
  intro n hn left suf hl hs
  have hr := hind n hn left suf ((efNO _ _).mpr hl) ((efNO _ _).mpr hs)
    (p2V n) (sV n) (p2V (sV n)) (mV (p2V n) left) (mV (nV 2) suf) (mV (p2V (sV n)) suf)
    ((eval_fPow2 _ _ _).mpr (p2VS hn)) ((efS _ _ _).mpr (sVS n))
    ((eval_fPow2 _ _ _).mpr (p2VS (sVN hn))) ((efM _ _ _ _).mpr (mVS (p2VN hn) hl))
    ((eval_fBitCons false _ _ _).mpr (bitVal_spec false hs))
    ((efM _ _ _ _).mpr (mVS (p2VN (sVN hn)) hs))
  exact eval_fSafeReachV_mp hr
private theorem shift_right_finish_zero {a L : V} (ha : NO E a) (hL : NO E L) :
    SafeReachV 1 (aV (oV a) (mV (p2V a) L)) (zV : V)
               50 (aV (oV (sV a)) (mV (p2V (sV a)) L)) (tBV (nV 1)) := by
  have hX : NO E (aV (oV (sV a)) (mV (p2V (sV a)) L)) := aVN (oVN (sVN ha)) (mVN (p2VN (sVN ha)) hL)
  have h0 := step0R (q := 1) (by omega) rfl (aV (oV a) (mV (p2V a) L)) (zV : V) zN
  simp only [bitVal, ↓reduceIte] at h0; rw [mVz (nVN 2), oV_succ_mul ha hL] at h0
  have h1 := step0R (q := 81) (by omega) rfl (aV (oV (sV a)) (mV (p2V (sV a)) L)) (zV : V) zN
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1; rw [mVz (nVN 2)] at h1
  have h2 := step0R (q := 61) (by omega) rfl (mV (nV 2) (aV (oV (sV a)) (mV (p2V (sV a)) L))) (zV : V) zN
  simp only [bitVal, ↓reduceIte] at h2; rw [mVz (nVN 2)] at h2
  have h3 := step0L (q := 123) (b := true) (by omega) rfl (mV (nV 2) (aV (oV (sV a)) (mV (p2V (sV a)) L))) (zV : V) (mVN (nVN 2) hX) zN
  simp only [bitVal, ↓reduceIte] at h3
  rw [mVz (nVN 2), aVz (nVN 1)] at h3
  have h4 := step1L (q := 38) (b := false) (by omega) rfl (aV (oV (sV a)) (mV (p2V (sV a)) L)) (nV 1) hX (nVN 1)
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h4
  have ht1 : tBV (nV 1 : V) = nV 6 := by
    show tBV (sV (zV : V)) = nV 6
    rw [tBV_succ zN, tBV_zero, mVz (nVN 8), aVz (nVN 6)]
  have h6eq : mV (nV 2) (aV (nV 1) (mV (nV 2) (nV 1 : V))) = tBV (nV 1) := by
    rw [mulV_numV 2 1, addV_numV 1 2, mulV_numV 2 3, ht1]
  rw [h6eq] at h4
  exact (((h0.trans h1).trans h2).trans h3).trans (by
    have := h4; rwa [show aV (nV 1) (mV (nV 2) (nV 1 : V)) = aV (nV 1) (mV (nV 2) (aV (nV 1) (zV : V))) by rw [aVz (nVN 1)]] at this)
private theorem scan_left_50_block {v left suf : V} (hv : NO E v) (hl : NO E left) (hs : NO E suf) :
    SafeReachV 50 (aV (oV (sV v)) (mV (p2V (sV v)) (mV (nV 2) left))) (mV (nV 2) suf)
               50 left (rBlkV v (mV (nV 2) suf)) := by
  have h1 := step0L (q := 50) (b := true) (by omega) rfl (aV (oV v) (mV (p2V v) (mV (nV 2) left))) suf
    (aVN (oVN hv) (mVN (p2VN hv) (mVN (nVN 2) hl))) hs
  simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h1
  rw [oV_succ_mul hv (mVN (nVN 2) hl)] at h1
  rcases nCas v hv with hvz | ⟨v', hv'N, hv's⟩
  · have hv0 : v = zV := emU hvz zE; subst hv0
    rw [oV_zero, p2V_zero, one_mulV (mVN (nVN 2) hl), zaV _ (mVN (nVN 2) hl)] at h1
    have h2 := step1L (q := 38) (b := false) (by omega) rfl left (mV (nV 2) suf) hl (mVN (nVN 2) hs)
    simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at h2
    have hrb0 : mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf))) = rBlkV zV (mV (nV 2) suf) := by
      unfold rBlkV
      have ho1 : oV (sV (zV : V)) = nV 1 := oV_num 1
      have hp1 : p2V (sV (zV : V)) = nV 2 := p2V_num 1
      rw [ho1, hp1]
    rw [hrb0] at h2
    exact h1.trans h2
  · have hveq : v = sV v' := suU hv's (sVS v'); subst hveq
    have h2 := step1L (q := 38) (b := true) (by omega) rfl (aV (oV v') (mV (p2V v') (mV (nV 2) left))) (mV (nV 2) suf)
      (aVN (oVN hv'N) (mVN (p2VN hv'N) (mVN (nVN 2) hl))) (mVN (nVN 2) hs)
    simp only [bitVal, ↓reduceIte] at h2
    rw [oV_succ_mul hv'N (mVN (nVN 2) hl)] at h2
    have h3 := scan_left_ones 50 (by omega) rfl v' hv'N (mV (nV 2) left) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))
      (mVN (nVN 2) hl) (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs)))
    have h3out : aV (oV v') (mV (p2V v') (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (mV (nV 2) suf)))))) =
        aV (oV (sV (sV v'))) (mV (p2V (sV (sV v'))) (mV (nV 2) suf)) := by
      rw [oV_shift_left hv'N (aVN (nVN 1) (mVN (nVN 2) (mVN (nVN 2) hs))),
        oV_shift_left (sVN hv'N) (mVN (nVN 2) hs)]
    rw [h3out] at h3
    have h4 := step1L (q := 50) (b := false) (by omega) rfl left
      (aV (oV (sV v')) (mV (p2V (sV v')) (mV (nV 2) suf))) hl (aVN (oVN (sVN hv'N)) (mVN (p2VN (sVN hv'N)) (mVN (nVN 2) hs)))
    simp only [bvT, bvF] at h4
    rw [oV_succ_mul (sVN hv'N) (mVN (nVN 2) hs)] at h4
    unfold rBlkV
    exact ((h1.trans h2).trans h3).trans h4
private theorem shift_right_1_81_and_back_tail :
    ∀ t, NO E t → ∀ a L, NO E a → NO E L →
      SafeReachV 1 (aV (oV a) (mV (p2V a) L)) (tBV t)
                 50 (aV (oV (sV a)) (mV (p2V (sV a)) L)) (tBV (sV t)) := by
  let body : Formula :=
    .all (.all (.imp (fNatObject 1) (.imp (fNatObject 0)
      (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all
        (.imp (fOnes 11 9) (.imp (fPow2 11 8) (.imp (fMul 8 10 7) (.imp (fAdd 9 7 6)
          (.imp (fSucc 11 5) (.imp (fOnes 5 4) (.imp (fPow2 5 3) (.imp (fMul 3 10 2) (.imp (fAdd 4 2 1)
            (.imp (fTailBitsV 12 0)
              (.all (.all (.imp (fSucc 14 1) (.imp (fTailBitsV 1 0) (fSafeReachV 1 50 8 2 3 0))))))))))))))))))))))))))))
  have hB : Bound body 1 :=
    ⟨bfNO (by omega), ⟨bfNO (by omega),
      ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
          ⟨bfS (by omega) (by omega), ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
            ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
              ⟨bound_fTailBitsV (by omega) (by omega),
                ⟨bfS (by omega) (by omega), ⟨bound_fTailBitsV (by omega) (by omega),
                  bound_fSafeReachV 1 50 (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hind := omInd 0 body hB (fun _ => Classical.choice hZFC.ne)
    (fun z hz a L ha hL oa pa pL X sa osa psa psL Y tb hoa hpa hpL hX hsa hosa hpsa hpsL hY htb st stb hst hstb => by
      have hzeq := emU hz zE; subst hzeq
      have ha' : NO E a := (efNO _ _).mp ha; have hL' : NO E L := (efNO _ _).mp hL
      have := (oV_iff ha').mp ((eval_fOnes _ _ _).mp hoa); subst this
      have := (p2V_iff ha').mp ((eval_fPow2 _ _ _).mp hpa); subst this
      have := (mIff (p2VN ha') hL').mp ((efM _ _ _ _).mp hpL); subst this
      have := (aIff (oVN ha') (mVN (p2VN ha') hL')).mp ((efA _ _ _ _).mp hX); subst this
      have := suU ((efS _ _ _).mp hsa) (sVS a); subst this
      have := (oV_iff (sVN ha')).mp ((eval_fOnes _ _ _).mp hosa); subst this
      have := (p2V_iff (sVN ha')).mp ((eval_fPow2 _ _ _).mp hpsa); subst this
      have := (mIff (p2VN (sVN ha')) hL').mp ((efM _ _ _ _).mp hpsL); subst this
      have := (aIff (oVN (sVN ha')) (mVN (p2VN (sVN ha')) hL')).mp ((efA _ _ _ _).mp hY); subst this
      have := (tBV_iff zN).mp ((eval_fTailBitsV _ _ _).mp htb); subst this
      have := suU ((efS _ _ _).mp hst) (sVS (zV : V)); subst this
      have := (tBV_iff (sVN (zN : NO E (zV : V)))).mp ((eval_fTailBitsV _ _ _).mp hstb); subst this
      apply eval_fSafeReachV_mpr
      · exact aVN (oVN ha') (mVN (p2VN ha') hL')
      · exact tBVN zN
      dsimp only [pushValue]
      rw [tBV_zero]
      exact shift_right_finish_zero ha' hL')
    (fun t t' ht htt' ih a L ha hL oa pa pL X sa osa psa psL Y tb hoa hpa hpL hX hsa hosa hpsa hpsL hY htb st stb hst hstb => by
      have ht' := suU htt' (sVS t); subst ht'
      have ha' : NO E a := (efNO _ _).mp ha; have hL' : NO E L := (efNO _ _).mp hL
      have := (oV_iff ha').mp ((eval_fOnes _ _ _).mp hoa); subst this
      have := (p2V_iff ha').mp ((eval_fPow2 _ _ _).mp hpa); subst this
      have := (mIff (p2VN ha') hL').mp ((efM _ _ _ _).mp hpL); subst this
      have := (aIff (oVN ha') (mVN (p2VN ha') hL')).mp ((efA _ _ _ _).mp hX); subst this
      have := suU ((efS _ _ _).mp hsa) (sVS a); subst this
      have := (oV_iff (sVN ha')).mp ((eval_fOnes _ _ _).mp hosa); subst this
      have := (p2V_iff (sVN ha')).mp ((eval_fPow2 _ _ _).mp hpsa); subst this
      have := (mIff (p2VN (sVN ha')) hL').mp ((efM _ _ _ _).mp hpsL); subst this
      have := (aIff (oVN (sVN ha')) (mVN (p2VN (sVN ha')) hL')).mp ((efA _ _ _ _).mp hY); subst this
      have := (tBV_iff (sVN ht)).mp ((eval_fTailBitsV _ _ _).mp htb); subst this
      have := suU ((efS _ _ _).mp hst) (sVS (sV t)); subst this
      have := (tBV_iff (sVN (sVN ht))).mp ((eval_fTailBitsV _ _ _).mp hstb); subst this
      apply eval_fSafeReachV_mpr
      · exact aVN (oVN ha') (mVN (p2VN ha') hL')
      · exact tBVN (sVN ht)
      dsimp only [pushValue]
      let Y0 := aV (oV (sV a)) (mV (p2V (sV a)) L)
      have hY0N : NO E Y0 := aVN (oVN (sVN ha')) (mVN (p2VN (sVN ha')) hL')
      have htb_form : tBV (sV t) = mV (nV 2) (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (tBV t))))) := by
        rw [tBV_succ ht, aVLd (nVN 2) (nVN 1) _ (mVN (nVN 2) (tBVN ht)), mulV_numV 2 1,
          ← aVa (nVN 1) (nVN 2) _ (mVN (nVN 2) (mVN (nVN 2) (tBVN ht))), addV_numV 1 2,
          aVLd (nVN 2) (nVN 3) _ (mVN (nVN 2) (mVN (nVN 2) (tBVN ht))), mulV_numV 2 3,
          ← mVa (nVN 2) (nVN 2) (mVN (nVN 2) (tBVN ht)),
          mulV_numV 2 2, ← mVa (nVN 4) (nVN 2) (tBVN ht), mulV_numV 4 2]
      have hs0 := step0R (q := 1) (by omega) rfl (aV (oV a) (mV (p2V a) L))
        (aV (nV 1) (mV (nV 2) (aV (nV 1) (mV (nV 2) (tBV t)))))
        (aVN (nVN 1) (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) (tBVN ht)))))
      simp only [bitVal, ↓reduceIte] at hs0; rw [← htb_form, oV_succ_mul ha' hL'] at hs0
      have hs1 := step1R (q := 81) (by omega) rfl Y0 (aV (nV 1) (mV (nV 2) (tBV t))) (aVN (nVN 1) (mVN (nVN 2) (tBVN ht)))
      simp only [bitVal, Bool.false_eq_true, ↓reduceIte] at hs1
      have hs2 := step1R (q := 1) (by omega) rfl (mV (nV 2) Y0) (tBV t) (tBVN ht)
      simp only [bitVal, ↓reduceIte] at hs2
      have h1form : aV (nV 1) (mV (nV 2) (mV (nV 2) Y0)) = aV (oV (nV 1)) (mV (p2V (nV 1)) (mV (nV 2) Y0)) := by
        rw [oV_num 1, p2V_num 1]
      rw [h1form] at hs2
      have hih := eval_fSafeReachV_mp
        (ih (nV 1) (mV (nV 2) Y0) ((efNO _ _).mpr (nVN 1)) ((efNO _ _).mpr (mVN (nVN 2) hY0N))
          (oV (nV 1)) (p2V (nV 1)) (mV (p2V (nV 1)) (mV (nV 2) Y0))
          (aV (oV (nV 1)) (mV (p2V (nV 1)) (mV (nV 2) Y0)))
          (sV (nV 1)) (oV (sV (nV 1))) (p2V (sV (nV 1))) (mV (p2V (sV (nV 1))) (mV (nV 2) Y0))
          (aV (oV (sV (nV 1))) (mV (p2V (sV (nV 1))) (mV (nV 2) Y0)))
          (tBV t)
          ((eval_fOnes _ _ _).mpr (oVS (nVN 1))) ((eval_fPow2 _ _ _).mpr (p2VS (nVN 1)))
          ((efM _ _ _ _).mpr (mVS (p2VN (nVN 1)) (mVN (nVN 2) hY0N)))
          ((efA _ _ _ _).mpr (aVS (oVN (nVN 1)) (mVN (p2VN (nVN 1)) (mVN (nVN 2) hY0N))))
          ((efS _ _ _).mpr (sVS (nV 1))) ((eval_fOnes _ _ _).mpr (oVS (sVN (nVN 1))))
          ((eval_fPow2 _ _ _).mpr (p2VS (sVN (nVN 1))))
          ((efM _ _ _ _).mpr (mVS (p2VN (sVN (nVN 1))) (mVN (nVN 2) hY0N)))
          ((efA _ _ _ _).mpr (aVS (oVN (sVN (nVN 1))) (mVN (p2VN (sVN (nVN 1))) (mVN (nVN 2) hY0N))))
          ((eval_fTailBitsV _ _ _).mpr (tBVS ht))
          (sV t) (tBV (sV t)) ((efS _ _ _).mpr (sVS t)) ((eval_fTailBitsV _ _ _).mpr (tBVS (sVN ht))))
      dsimp only [pushValue] at hih
      have hback := scan_left_50_block (nVN 1) hY0N (aVN (nVN 1) (mVN (nVN 2) (aVN (nVN 1) (mVN (nVN 2) (tBVN ht)))))
      rw [← htb_form, ← tBV_succ_eq_rBlk (sVN ht)] at hback
      exact (((hs0.trans hs1).trans hs2).trans hih).trans hback)
  intro t ht a L ha hL
  have hr := hind t ht a L ((efNO _ _).mpr ha) ((efNO _ _).mpr hL)
    (oV a) (p2V a) (mV (p2V a) L) (aV (oV a) (mV (p2V a) L))
    (sV a) (oV (sV a)) (p2V (sV a)) (mV (p2V (sV a)) L) (aV (oV (sV a)) (mV (p2V (sV a)) L))
    (tBV t)
    ((eval_fOnes _ _ _).mpr (oVS ha)) ((eval_fPow2 _ _ _).mpr (p2VS ha))
    ((efM _ _ _ _).mpr (mVS (p2VN ha) hL))
    ((efA _ _ _ _).mpr (aVS (oVN ha) (mVN (p2VN ha) hL)))
    ((efS _ _ _).mpr (sVS a)) ((eval_fOnes _ _ _).mpr (oVS (sVN ha)))
    ((eval_fPow2 _ _ _).mpr (p2VS (sVN ha)))
    ((efM _ _ _ _).mpr (mVS (p2VN (sVN ha)) hL))
    ((efA _ _ _ _).mpr (aVS (oVN (sVN ha)) (mVN (p2VN (sVN ha)) hL)))
    ((eval_fTailBitsV _ _ _).mpr (tBVS ht))
    (sV t) (tBV (sV t)) ((efS _ _ _).mpr (sVS t)) ((eval_fTailBitsV _ _ _).mpr (tBVS (sVN ht)))
  exact eval_fSafeReachV_mp hr
private theorem toGlobalSR {q q' : Nat} {l r l' r' : V} (h : SafeReachV q l r q' l' r') :
    PalomarZF207TMGadgets.SafeReachV E q l r q' l' r' := by
  intro hl hr qv c hqv hc
  have hqe : qv = nV q := nmU hqv (nVnm q); subst hqe
  obtain ⟨c', hc', hir⟩ := h hl hr c hc
  exact ⟨nV q', c', nVnm q', hc', hir⟩
private theorem scan_bundle_main : InternalScanBundle E := by
  refine ⟨pow2_exists, fun _ _ _ => pow2_unique, ?_, ?_, ?_, ?_,
    tailBitsV_exists, fun _ _ _ => tailBitsV_unique, ?_, ?_,
    fun _ => internalReach_refl, fun _ _ => internalReach_one,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z one hz h1
    rw [emU hz zE, nmU h1 (nVnm 1)]; exact pow2_zero
  · intro n p ns two p2 hp hns h2 hm
    have hnse : ns = sV n := suU hns (sVS n); subst hnse
    have hp2e : p2 = mV (nV 2) p := (mIff (nVN 2) hp.2.1).mp (nmU h2 (nVnm 2) ▸ hm); subst hp2e
    exact pow2_succ hp
  · intro a b ab pa pb pab hpa hpb hab hm
    rw [(p2V_iff hpa.1).mp hpa, (p2V_iff hpb.1).mp hpb] at hm
    have habe : ab = aV a b := (aIff hpa.1 hpb.1).mp hab; subst habe
    have hpabe : pab = mV (p2V a) (p2V b) := (mIff (p2VN hpa.1) (p2VN hpb.1)).mp hm; subst hpabe
    rw [← p2V_add hpa.1 b hpb.1]; exact p2VS (aVN hpa.1 hpb.1)
  · intro n p hp
    rw [(p2V_iff hp.1).mp hp]; exact p2V_pos n hp.1
  · intro z hz; rw [emU hz zE]; exact tailBitsV_zero
  · intro t r ts six eight prod res ht hts h6 h8 hm ha
    have htse : ts = sV t := suU hts (sVS t); subst htse
    have hpe : prod = mV (nV 8) r := (mIff (nVN 8) ht.2.1).mp (nmU h8 (nVnm 8) ▸ hm); subst hpe
    have hrese : res = aV (nV 6) (mV (nV 8) r) := (aIff (nVN 6) (mVN (nVN 8) ht.2.1)).mp (nmU h6 (nVnm 6) ▸ ha); subst hrese
    exact tailBitsV_succ ht
  · intro q hq hrow n o p left suf ps rs pl rl ho hp hl hs hps hrs hpl hrl
    have hoe := (oV_iff ho.1).mp ho; subst hoe
    have hpe := (p2V_iff hp.1).mp hp; subst hpe
    have hpse := (mIff (p2VN hp.1) hs).mp hps; subst hpse
    have hrse := (aIff (oVN ho.1) (mVN (p2VN hp.1) hs)).mp hrs; subst hrse
    have hple := (mIff (p2VN hp.1) hl).mp hpl; subst hple
    have hrle := (aIff (oVN ho.1) (mVN (p2VN hp.1) hl)).mp hrl; subst hrle
    exact toGlobalSR (scan_right_ones_keep q hq hrow n ho.1 left suf hl hs)
  · intro q hq hrow n o p left suf ps rs pl ho hp hl hs hps hrs hpl
    have hoe := (oV_iff ho.1).mp ho; subst hoe
    have hpe := (p2V_iff hp.1).mp hp; subst hpe
    have hpse := (mIff (p2VN hp.1) hs).mp hps; subst hpse
    have hrse := (aIff (oVN ho.1) (mVN (p2VN hp.1) hs)).mp hrs; subst hrse
    have hple := (mIff (p2VN hp.1) hl).mp hpl; subst hple
    exact toGlobalSR (scan_right_ones_erase q hq hrow n ho.1 left suf hl hs)
  · intro q hq hrow n o p left suf ps pl rl ho hp hl hs hps hpl hrl
    have hoe := (oV_iff ho.1).mp ho; subst hoe
    have hpe := (p2V_iff hp.1).mp hp; subst hpe
    have hpse := (mIff (p2VN hp.1) hs).mp hps; subst hpse
    have hple := (mIff (p2VN hp.1) hl).mp hpl; subst hple
    have hrle := (aIff (oVN ho.1) (mVN (p2VN hp.1) hl)).mp hrl; subst hrle
    exact toGlobalSR (scan_right_zeros_fill q hq hrow n ho.1 left suf hl hs)
  · intro q hq hrow n p left suf ps pl hp hl hs hps hpl
    have hpe := (p2V_iff hp.1).mp hp; subst hpe
    have hpse := (mIff (p2VN hp.1) hs).mp hps; subst hpse
    have hple := (mIff (p2VN hp.1) hl).mp hpl; subst hple
    exact toGlobalSR (scan_right_zeros_keep q hq hrow n hp.1 left suf hl hs)
  · intro q hq hrow n o p left suf pl rl s1 ps1 rs1 ho hp hl hs hpl hrl hs1 hps1 hrs1
    have hoe := (oV_iff ho.1).mp ho; subst hoe
    have hpe := (p2V_iff hp.1).mp hp; subst hpe
    have hple := (mIff (p2VN hp.1) hl).mp hpl; subst hple
    have hrle := (aIff (oVN ho.1) (mVN (p2VN hp.1) hl)).mp hrl; subst hrle
    have hs1e : s1 = aV (nV 1) (mV (nV 2) suf) := by
      rcases hs1 with ⟨b, two, tw, hb, h2, hm, ha⟩
      have := nmU hb (nVnm 1); subst this
      have := nmU h2 (nVnm 2); subst this
      have := (mIff (nVN 2) hs).mp hm; subst this
      exact (aIff (nVN 1) (mVN (nVN 2) hs)).mp ha
    subst hs1e
    have hs1N := aVN (nVN 1) (mVN (nVN 2) hs)
    have hps1e := (mIff (p2VN hp.1) hs1N).mp hps1; subst hps1e
    have hrs1e := (aIff (oVN ho.1) (mVN (p2VN hp.1) hs1N)).mp hrs1; subst hrs1e
    exact toGlobalSR (scan_left_ones q hq hrow n ho.1 left suf hl hs)
  · intro q hq hrow n sn p psn left suf pl s0 psns hp hsn hpsn hl hs hpl hs0 hpsns
    have hpe := (p2V_iff hp.1).mp hp; subst hpe
    have hsne := suU hsn (sVS n); subst hsne
    have hpsne := (p2V_iff (sVN hp.1)).mp hpsn; subst hpsne
    have hple := (mIff (p2VN hp.1) hl).mp hpl; subst hple
    have hs0e : s0 = mV (nV 2) suf := by
      rcases hs0 with ⟨b, two, tw, hb, h2, hm, ha⟩
      have := nmU hb zE; subst this
      have := nmU h2 (nVnm 2); subst this
      have := (mIff (nVN 2) hs).mp hm; subst this
      have := (aIff zN (mVN (nVN 2) hs)).mp ha
      rwa [zaV _ (mVN (nVN 2) hs)] at this
    subst hs0e
    have hpsnse := (mIff (p2VN (sVN hp.1)) hs).mp hpsns; subst hpsnse
    exact toGlobalSR (scan_left_zeros q hq hrow n hp.1 left suf hl hs)
  · intro t st a sa L oa pa pL X osa psa psL Y tb stb htb hst hstb hoa hpa hL hpL hX hsa hosa hpsa hpsL hY
    have := (tBV_iff htb.1).mp htb; subst this
    have := suU hst (sVS t); subst this
    have := (tBV_iff (sVN htb.1)).mp hstb; subst this
    have := (oV_iff hoa.1).mp hoa; subst this
    have := (p2V_iff hpa.1).mp hpa; subst this
    have := (mIff (p2VN hpa.1) hL).mp hpL; subst this
    have := (aIff (oVN hoa.1) (mVN (p2VN hpa.1) hL)).mp hX; subst this
    have := suU hsa (sVS a); subst this
    have := (oV_iff (sVN hoa.1)).mp hosa; subst this
    have := (p2V_iff (sVN hpa.1)).mp hpsa; subst this
    have := (mIff (p2VN (sVN hpa.1)) hL).mp hpsL; subst this
    have := (aIff (oVN (sVN hoa.1)) (mVN (p2VN (sVN hpa.1)) hL)).mp hY; subst this
    exact toGlobalSR (shift_right_1_81_and_back_tail t htb.1 a L hoa.1 hL)
end ZFModel
end SolInternalTMScanLoops
theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      PalomarZF207TMGadgets.InternalScanBundle E :=
  fun _ _ hNE hM => @SolInternalTMScanLoops.scan_bundle_main _ _ ⟨hM, hNE⟩
