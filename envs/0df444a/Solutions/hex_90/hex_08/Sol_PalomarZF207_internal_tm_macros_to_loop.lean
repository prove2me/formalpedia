-- Prove2me | solution 1 for PalomarZF207.internal_tm_macros_to_loop
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-11-27T15:59:24.697046+00:00
-- url     : https://prove2.me/submissions/721b69f4-3f6b-4679-a1da-bfa9ec8166ef

import Definitions.hex_ad.hex_83.Def_palomar_zf207_history
import Definitions.hex_eb.hex_f3.Def_palomar_zf207_zf
import Definitions.hex_13.hex_74.Def_palomar_zf207_internal_prov
import Definitions.hex_dc.hex_c3.Def_palomar_zf207_internal_tm
import Definitions.hex_a9.hex_d6.Def_palomar_zf207_tm_check
import Definitions.hex_f1.hex_cc.Def_palomar_zf207_internal_rm
import Theorems.hex_73.hex_a3.Thm_PalomarZF207_internal_startup_and_linkedHalts
import Theorems.hex_47.hex_37.Thm_PalomarZF207_tm_bops_part1
import Theorems.hex_0d.hex_01.Thm_PalomarZF207_tm_bops_part2
import Theorems.hex_b6.hex_4d.Thm_PalomarZF207_tm_bops_part3
import Theorems.hex_aa.hex_55.Thm_PalomarZF207_tm_bops_part4
import Theorems.hex_b3.hex_ba.Thm_PalomarZF207_tm_bops_part5
open PalomarZF207
open PalomarZF207History
open PalomarZF207Internal
open PalomarZF207InternalTM
open PalomarZF207TMCheck
open PalomarZF207InternalRM
namespace SolInternalMacrosToLoop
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
private abbrev RR {V : Type} := @RegReachV V
private abbrev R9 := @Regs9
private abbrev R9N {V : Type} := @Regs9Nat V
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
private theorem tri_mono :
    ∀ b, NO E b → ∀ a, NO E a → (a = b ∨ E a b) →
      mV a (sV a) = mV b (sV b) ∨
      E (mV a (sV a)) (mV b (sV b)) := by
  let body : Formula := .all (.imp (fNatObject 0) (.imp (.or (.eq 0 1) (.mem 0 1))
    (.ex (.ex (.ex (.ex (.and (fSucc 4 3) (.and (fSucc 5 2)
      (.and (fMul 4 3 1) (.and (fMul 5 2 0) (.or (.eq 1 0) (.mem 1 0))))))))))))
  have h := omInd 0 body
    ⟨bfNO (by omega), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      ⟨bfS (by omega) (by omega), ⟨bfS (by omega) (by omega),
        ⟨bfM (by omega) (by omega) (by omega), ⟨bfM (by omega) (by omega) (by omega),
          ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩⟩⟩⟩⟩⟩
    (fun _ => Classical.choice hZFC.ne)
    (fun z hz a ha0 hle => by
      have ha : NO E a := (efNO _ _).mp ha0
      dsimp only [eval, pushValue] at hle
      rcases hle with rfl | haz
      · exact ⟨sV a, sV a, mV a (sV a), mV a (sV a),
          (efS _ _ _).mpr (sVS a), (efS _ _ _).mpr (sVS a),
          (efM _ _ _ _).mpr (mVS ha (sVN ha)),
          (efM _ _ _ _).mpr (mVS ha (sVN ha)), Or.inl rfl⟩
      · exact False.elim (hz a haz))
    (fun b b' hb hbb' ih a ha0 hle => by
      have ha : NO E a := (efNO _ _).mp ha0
      have hb' := suU hbb' (sVS b); subst hb'
      dsimp only [eval, pushValue] at hle
      rcases hle with heqa | hab'
      · rw [heqa]
        have ha' : NO E (sV b) := sVN hb
        exact ⟨sV (sV b), sV (sV b),
          mV (sV b) (sV (sV b)),
          mV (sV b) (sV (sV b)),
          (efS _ _ _).mpr (sVS _), (efS _ _ _).mpr (sVS _),
          (efM _ _ _ _).mpr (mVS ha' (sVN ha')),
          (efM _ _ _ _).mpr (mVS ha' (sVN ha')), Or.inl rfl⟩
      · have hab : a = b ∨ E a b := by rcases (hbb' a).mp hab' with h1 | h2; exact Or.inr h1; exact Or.inl h2
        obtain ⟨a1, b1, pa, pb, ha1, hb1, hpa, hpb, hle0⟩ := ih a ((efNO _ _).mpr ha) hab
        have ha1e := suU ((efS _ _ _).mp ha1) (sVS a); subst ha1e
        have hb1e := suU ((efS _ _ _).mp hb1) (sVS b); subst hb1e
        have hpae := (mIff ha (sVN ha)).mp ((efM _ _ _ _).mp hpa); subst hpae
        have hpbe := (mIff hb (sVN hb)).mp ((efM _ _ _ _).mp hpb); subst hpbe
        have hb1N := sVN hb
        have hpb_le : mV b (sV b) = mV (sV b) (sV (sV b)) ∨
            E (mV b (sV b)) (mV (sV b) (sV (sV b))) := by
          rw [tri_succ_mulV hb]
          exact addV_le_left (mVN hb hb1N) _ (mVN (nVN 2) hb1N)
        refine ⟨sV a, sV (sV b),
          mV a (sV a), mV (sV b) (sV (sV b)),
          (efS _ _ _).mpr (sVS a), (efS _ _ _).mpr (sVS _),
          (efM _ _ _ _).mpr (mVS ha (sVN ha)),
          (efM _ _ _ _).mpr (mVS hb1N (sVN hb1N)), ?_⟩
        dsimp only [eval, pushValue] at hle0 ⊢
        rcases hle0 with h1 | h1 <;> rcases hpb_le with h2 | h2
        · exact Or.inl (h1.trans h2)
        · exact Or.inr (h1 ▸ h2)
        · exact Or.inr (h2 ▸ h1)
        · exact Or.inr (nat_lt_trans _ (mVN hb1N (sVN hb1N)) _ _ h1 h2))
  intro b hb a ha hle
  obtain ⟨a1, b1, pa, pb, ha1, hb1, hpa, hpb, hres⟩ := h b hb a ((efNO _ _).mpr ha) hle
  have ha1e := suU ((efS _ _ _).mp ha1) (sVS a); subst ha1e
  have hb1e := suU ((efS _ _ _).mp hb1) (sVS b); subst hb1e
  have hpae := (mIff ha (sVN ha)).mp ((efM _ _ _ _).mp hpa); subst hpae
  have hpbe := (mIff hb (sVN hb)).mp ((efM _ _ _ _).mp hpb); subst hpbe
  exact hres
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
private theorem cantor_zero_zero :
    Cantor E (zV) (zV) (zV) := by
  apply cantor_of_formula (zN) (zN) (zN)
  rw [aVz (zN), mVz (nVN 2),
    mVs (zN) (zN), mVz (zN),
    aVz (zN), aVz (zN)]
private theorem cantor_step_succ {a' b p : V}
    (ha' : NO E a') (hb : NO E b) (hc : Cantor E (sV a') b p) :
    Cantor E a' (sV b) (sV p) := by
  have hp := hc.2.2.1
  have h2p := cEqF hc
  have hsum : aV (sV a') b = aV a' (sV b) := by
    rw [saV ha' b hb, aVs ha' hb]
  apply cantor_of_formula ha' (sVN hb) (sVN hp)
  rw [mVs (nVN 2) hp, h2p, hsum,
    aVa (mVN (aVN ha' (sVN hb))
      (sVN (aVN ha' (sVN hb))))
      (mVN (nVN 2) hb) (nV 2) (nVN 2),
    ← mVs (nVN 2) hb]
private theorem cantor_step_zero {b p : V}
    (hb : NO E b) (hc : Cantor E (zV) b p) :
    Cantor E (sV b) (zV) (sV p) := by
  have hp := hc.2.2.1; have hb1 := sVN hb
  have h2p := cEqF hc
  rw [zaV b hb] at h2p
  apply cantor_of_formula hb1 (zN) (sVN hp)
  rw [aVz hb1, mVz (nVN 2),
    aVz (mVN hb1 (sVN hb1)),
    mVs (nVN 2) hp, h2p,
    aVa (mVN hb hb1) (mVN (nVN 2) hb) (nV 2) (nVN 2),
    ← mVs (nVN 2) hb, ← tri_succ_mulV hb]
private theorem cInj {a₁ b₁ a₂ b₂ p : V}
    (h1 : Cantor E a₁ b₁ p) (h2 : Cantor E a₂ b₂ p) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha1 := h1.1; have hb1 := h1.2.1; have ha2 := h2.1; have hb2 := h2.2.1
  let s1 := aV a₁ b₁; let s2 := aV a₂ b₂
  have hs1 := aVN ha1 hb1; have hs2 := aVN ha2 hb2
  have heq : aV (mV s1 (sV s1)) (mV (nV 2) b₁) =
      aV (mV s2 (sV s2)) (mV (nV 2) b₂) :=
    (cEqF h1).symm.trans (cEqF h2)
  have h_not_lt : ∀ x y u v, NO E x → NO E y → NO E u → NO E v →
      E (aV x y) (aV u v) →
      aV (mV (aV x y) (sV (aV x y))) (mV (nV 2) y) =
      aV (mV (aV u v) (sV (aV u v))) (mV (nV 2) v) →
      False := by
    intro x y u v hx hy hu hv hlt hEq
    let sx := aV x y; let su := aV u v
    have hsx := aVN hx hy; have hsu := aVN hu hv
    have hsx1_le : sV sx = su ∨ E (sV sx) su :=
      (nat_succ_le_iff hsx (sVS sx) su hsu).mp hlt
    have hy_lt : E y (sV sx) := by
      have hyle : y = sx ∨ E y sx := by
        have := addV_le_left hy x hx; rwa [aVc hy x hx] at this
      rcases hyle with hyeq | hylt
      · rw [← hyeq]; exact (sVS y y).mpr (Or.inr rfl)
      · exact (sVS sx y).mpr (Or.inl hylt)
    have h2y_lt : E (mV (nV 2) y) (mV (nV 2) (sV sx)) :=
      two_mulV_lt hy (sVN hsx) hy_lt
    have hlhs_lt : E (aV (mV sx (sV sx)) (mV (nV 2) y))
        (mV (sV sx) (sV (sV sx))) := by
      rw [tri_succ_mulV hsx]
      exact addV_lt_addV_left (mVN hsx (sVN hsx)) _
        (mVN (nVN 2) (sVN hsx)) _
        (mVN (nVN 2) hy) h2y_lt
    have htri_le := tri_mono su hsu (sV sx) (sVN hsx) hsx1_le
    have hlhs_lt_su : E (aV (mV sx (sV sx)) (mV (nV 2) y))
        (mV su (sV su)) := by
      rcases htri_le with he | hl
      · exact he ▸ hlhs_lt
      · exact nat_lt_trans _ (mVN hsu (sVN hsu)) _ _ hlhs_lt hl
    have hrhs_ge := addV_le_left (mVN hsu (sVN hsu))
      (mV (nV 2) v) (mVN (nVN 2) hv)
    rw [← hEq] at hrhs_ge
    rcases hrhs_ge with he | hl
    · exact mem_irrefl _ (he ▸ hlhs_lt_su)
    · exact mem_asymm hlhs_lt_su hl
  have hs_eq : s1 = s2 := by
    rcases nTri s1 hs1 s2 hs2 with hlt | heqS | hgt
    · exact False.elim (h_not_lt a₁ b₁ a₂ b₂ ha1 hb1 ha2 hb2 hlt heq)
    · exact heqS
    · exact False.elim (h_not_lt a₂ b₂ a₁ b₁ ha2 hb2 ha1 hb1 hgt heq.symm)
  rw [hs_eq] at heq
  have h2b := addV_cancel_left (mVN hs2 (sVN hs2))
    (mVN (nVN 2) hb1) (mVN (nVN 2) hb2) heq
  have hb_eq : b₁ = b₂ := tmInj hb1 hb2 h2b
  have ha_eq : a₁ = a₂ := by
    have h1' : aV b₂ a₁ = aV b₂ a₂ := by
      dsimp only [s1, s2] at hs_eq
      rw [hb_eq] at hs_eq
      rw [aVc hb2 a₁ ha1, aVc hb2 a₂ ha2]
      exact hs_eq
    exact addV_cancel_left hb2 ha1 ha2 h1'
  exact ⟨ha_eq, hb_eq⟩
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
private def fRegBlockV (v suf res : Nat) : Formula :=
  .and (fNatObject v) (.and (fNatObject suf) (.and (fNatObject res)
    (.ex (.ex (.ex (.ex (.ex (.ex
      (.and (fSucc (v + 6) 5) (.and (fOnes 5 4) (.and (fPow2 5 3) (.and (fNumeral 2 2)
        (.and (fMul 3 (suf + 6) 1) (.and (fAdd 4 1 0) (fMul 2 0 (res + 6))))))))))))))))
private theorem bound_fRegBlockV {v suf res n : Nat} (hv : v < n) (hs : suf < n) (hr : res < n) :
    Bound (fRegBlockV v suf res) n :=
  ⟨bfNO hv, ⟨bfNO hs, ⟨bfNO hr,
    ⟨bfS (by omega) (by omega), ⟨bound_fOnes (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
      ⟨bound_fNumeral (by omega), ⟨bfM (by omega) (by omega) (by omega),
        ⟨bfA (by omega) (by omega) (by omega), bfM (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fRegBlockV (v suf res : Nat) (s : Nat → V) :
    eval E (fRegBlockV v suf res) s ↔ RegBlockV E (s v) (s suf) (s res) :=
  ⟨fun ⟨hv, hs, hr, vs, o, p, two, prod, sum, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨(efNO _ _).mp hv, (efNO _ _).mp hs, (efNO _ _).mp hr,
      vs, o, p, two, prod, sum, (efS _ _ _).mp h1, (eval_fOnes _ _ _).mp h2, (eval_fPow2 _ _ _).mp h3,
      (efN _ _ _).mp h4, (efM _ _ _ _).mp h5, (efA _ _ _ _).mp h6, (efM _ _ _ _).mp h7⟩,
   fun ⟨hv, hs, hr, vs, o, p, two, prod, sum, h1, h2, h3, h4, h5, h6, h7⟩ =>
    ⟨(efNO _ _).mpr hv, (efNO _ _).mpr hs, (efNO _ _).mpr hr,
      vs, o, p, two, prod, sum, (efS _ _ _).mpr h1, (eval_fOnes _ _ _).mpr h2, (eval_fPow2 _ _ _).mpr h3,
      (efN _ _ _).mpr h4, (efM _ _ _ _).mpr h5, (efA _ _ _ _).mpr h6, (efM _ _ _ _).mpr h7⟩⟩
private def fRegsBitsV (r0 r1 r2 r3 r4 r5 r6 r7 r8 t res : Nat) : Formula :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex
    (.and (fTailBitsV (t + 13) 12)
      (.and (fRegBlockV (r8 + 13) 12 11) (.and (fRegBlockV (r7 + 13) 11 10)
        (.and (fRegBlockV (r6 + 13) 10 9) (.and (fRegBlockV (r5 + 13) 9 8)
          (.and (fRegBlockV (r4 + 13) 8 7) (.and (fRegBlockV (r3 + 13) 7 6)
            (.and (fRegBlockV (r2 + 13) 6 5) (.and (fRegBlockV (r1 + 13) 5 4)
              (.and (fRegBlockV (r0 + 13) 4 3)
                (.and (fNumeral 1 2) (.and (fNumeral 2 1) (.and (fMul 1 3 0) (fAdd 2 0 (res + 13)))))))))))))))))))))))))))
private theorem bound_fRegsBitsV {r0 r1 r2 r3 r4 r5 r6 r7 r8 t res n : Nat}
    (h0 : r0 < n) (h1 : r1 < n) (h2 : r2 < n) (h3 : r3 < n) (h4 : r4 < n)
    (h5 : r5 < n) (h6 : r6 < n) (h7 : r7 < n) (h8 : r8 < n) (ht : t < n) (hr : res < n) :
    Bound (fRegsBitsV r0 r1 r2 r3 r4 r5 r6 r7 r8 t res) n :=
  ⟨bound_fTailBitsV (by omega) (by omega),
    ⟨bound_fRegBlockV (by omega) (by omega) (by omega), ⟨bound_fRegBlockV (by omega) (by omega) (by omega),
      ⟨bound_fRegBlockV (by omega) (by omega) (by omega), ⟨bound_fRegBlockV (by omega) (by omega) (by omega),
        ⟨bound_fRegBlockV (by omega) (by omega) (by omega), ⟨bound_fRegBlockV (by omega) (by omega) (by omega),
          ⟨bound_fRegBlockV (by omega) (by omega) (by omega), ⟨bound_fRegBlockV (by omega) (by omega) (by omega),
            ⟨bound_fRegBlockV (by omega) (by omega) (by omega),
              ⟨bound_fNumeral (by omega), ⟨bound_fNumeral (by omega),
                ⟨bfM (by omega) (by omega) (by omega), bfA (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem eval_fRegsBitsV
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 t res : Nat) (s : Nat → V) :
    eval E (fRegsBitsV r0 r1 r2 r3 r4 r5 r6 r7 r8 t res) s ↔
      RegsBitsV E ⟨s r0, s r1, s r2, s r3, s r4, s r5, s r6, s r7, s r8⟩ (s t) (s res) :=
  ⟨fun ⟨s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, one, two, prod, ht, b8, b7, b6, b5, b4, b3, b2, b1, b0, h1, h2, hm, ha⟩ =>
    ⟨s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, one, two, prod,
      (eval_fTailBitsV _ _ _).mp ht,
      (eval_fRegBlockV _ _ _ _).mp b8, (eval_fRegBlockV _ _ _ _).mp b7, (eval_fRegBlockV _ _ _ _).mp b6,
      (eval_fRegBlockV _ _ _ _).mp b5, (eval_fRegBlockV _ _ _ _).mp b4, (eval_fRegBlockV _ _ _ _).mp b3,
      (eval_fRegBlockV _ _ _ _).mp b2, (eval_fRegBlockV _ _ _ _).mp b1, (eval_fRegBlockV _ _ _ _).mp b0,
      (efN _ _ _).mp h1, (efN _ _ _).mp h2, (efM _ _ _ _).mp hm, (efA _ _ _ _).mp ha⟩,
   fun ⟨s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, one, two, prod, ht, b8, b7, b6, b5, b4, b3, b2, b1, b0, h1, h2, hm, ha⟩ =>
    ⟨s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, one, two, prod,
      (eval_fTailBitsV _ _ _).mpr ht,
      (eval_fRegBlockV _ _ _ _).mpr b8, (eval_fRegBlockV _ _ _ _).mpr b7, (eval_fRegBlockV _ _ _ _).mpr b6,
      (eval_fRegBlockV _ _ _ _).mpr b5, (eval_fRegBlockV _ _ _ _).mpr b4, (eval_fRegBlockV _ _ _ _).mpr b3,
      (eval_fRegBlockV _ _ _ _).mpr b2, (eval_fRegBlockV _ _ _ _).mpr b1, (eval_fRegBlockV _ _ _ _).mpr b0,
      (efN _ _ _).mpr h1, (efN _ _ _).mpr h2, (efM _ _ _ _).mpr hm, (efA _ _ _ _).mpr ha⟩⟩
private def fFrameCodeV (pref m r0 r1 r2 r3 r4 r5 r6 r7 r8 t code : Nat) : Formula :=
  .and (fNatObject m) (.and (fNatObject t)
    (.and (fNatObject r0) (.and (fNatObject r1) (.and (fNatObject r2) (.and (fNatObject r3)
      (.and (fNatObject r4) (.and (fNatObject r5) (.and (fNatObject r6) (.and (fNatObject r7) (.and (fNatObject r8)
        (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex
          (.and (fNumeralBin 74 8) (.and (fNumeral 1 7) (.and (fNumeralBin 42 6) (.and (fNumeralBin pref 5)
            (.and (fAdd 6 (m + 9) 4) (.and (fPow2 4 3)
              (.and (fRegsBitsV (r0 + 9) (r1 + 9) (r2 + 9) (r3 + 9) (r4 + 9) (r5 + 9) (r6 + 9) (r7 + 9) (r8 + 9) (t + 9) 2)
                (.and (fMul 3 2 1) (.and (fAdd 5 1 0) (fConfCode 8 7 0 (code + 9))))))))))))))))))))))))))))))
private theorem bfFC {pref m r0 r1 r2 r3 r4 r5 r6 r7 r8 t code n : Nat}
    (hm : m < n) (h0 : r0 < n) (h1 : r1 < n) (h2 : r2 < n) (h3 : r3 < n) (h4 : r4 < n)
    (h5 : r5 < n) (h6 : r6 < n) (h7 : r7 < n) (h8 : r8 < n) (ht : t < n) (hc : code < n) :
    Bound (fFrameCodeV pref m r0 r1 r2 r3 r4 r5 r6 r7 r8 t code) n :=
  ⟨bfNO hm, ⟨bfNO ht,
    ⟨bfNO h0, ⟨bfNO h1, ⟨bfNO h2, ⟨bfNO h3,
      ⟨bfNO h4, ⟨bfNO h5, ⟨bfNO h6, ⟨bfNO h7, ⟨bfNO h8,
        ⟨bound_fNumeralBin 74 8 _ (by omega), ⟨bound_fNumeral (by omega), ⟨bound_fNumeralBin 42 6 _ (by omega),
          ⟨bound_fNumeralBin pref 5 _ (by omega), ⟨bfA (by omega) (by omega) (by omega), ⟨bound_fPow2 (by omega) (by omega),
            ⟨bound_fRegsBitsV (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
              ⟨bfM (by omega) (by omega) (by omega), ⟨bfA (by omega) (by omega) (by omega),
                bound_fConfCode (by omega) (by omega) (by omega) (by omega)⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
private theorem efFC
    (pref m r0 r1 r2 r3 r4 r5 r6 r7 r8 t code : Nat) (s : Nat → V) :
    eval E (fFrameCodeV pref m r0 r1 r2 r3 r4 r5 r6 r7 r8 t code) s ↔
      FrameCodeV E pref (s m) ⟨s r0, s r1, s r2, s r3, s r4, s r5, s r6, s r7, s r8⟩ (s t) (s code) := by
  constructor
  · rintro ⟨hm, ht, h0, h1, h2, h3, h4, h5, h6, h7, h8, q74, one, p42, prefV, exp, pexp, rb, prod, rightV,
      hq74, hone, hp42, hpref, hexp, hpexp, hrb, hprod, hright, hcc⟩
    exact ⟨(efNO _ _).mp hm, (efNO _ _).mp ht,
      ⟨(efNO _ _).mp h0, (efNO _ _).mp h1, (efNO _ _).mp h2,
       (efNO _ _).mp h3, (efNO _ _).mp h4, (efNO _ _).mp h5,
       (efNO _ _).mp h6, (efNO _ _).mp h7, (efNO _ _).mp h8⟩,
      q74, one, p42, prefV, exp, pexp, rb, prod, rightV,
      (efNB 74 _ _).mp hq74, (efN _ _ _).mp hone,
      (efNB 42 _ _).mp hp42, (efNB pref _ _).mp hpref,
      (efA _ _ _ _).mp hexp, (eval_fPow2 _ _ _).mp hpexp,
      (eval_fRegsBitsV _ _ _ _ _ _ _ _ _ _ _ _).mp hrb,
      (efM _ _ _ _).mp hprod, (efA _ _ _ _).mp hright,
      (eval_fConfCode _ _ _ _ _).mp hcc⟩
  · rintro ⟨hm, ht, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩, q74, one, p42, prefV, exp, pexp, rb, prod, rightV,
      hq74, hone, hp42, hpref, hexp, hpexp, hrb, hprod, hright, hcc⟩
    exact ⟨(efNO _ _).mpr hm, (efNO _ _).mpr ht,
      (efNO _ _).mpr h0, (efNO _ _).mpr h1, (efNO _ _).mpr h2,
      (efNO _ _).mpr h3, (efNO _ _).mpr h4, (efNO _ _).mpr h5,
      (efNO _ _).mpr h6, (efNO _ _).mpr h7, (efNO _ _).mpr h8,
      q74, one, p42, prefV, exp, pexp, rb, prod, rightV,
      (efNB 74 _ _).mpr hq74, (efN _ _ _).mpr hone,
      (efNB 42 _ _).mpr hp42, (efNB pref _ _).mpr hpref,
      (efA _ _ _ _).mpr hexp, (eval_fPow2 _ _ _).mpr hpexp,
      (eval_fRegsBitsV _ _ _ _ _ _ _ _ _ _ _ _).mpr hrb,
      (efM _ _ _ _).mpr hprod, (efA _ _ _ _).mpr hright,
      (eval_fConfCode _ _ _ _ _).mpr hcc⟩
attribute [irreducible] fFrameCodeV
private def mkRegs9 (s : Nat → V) (idx : Fin 9 → Nat) : R9 V :=
  ⟨s (idx 0), s (idx 1), s (idx 2), s (idx 3), s (idx 4), s (idx 5), s (idx 6), s (idx 7), s (idx 8)⟩
private def setIdx (k val : Nat) (idx : Fin 9 → Nat) : Fin 9 → Nat :=
  fun i => if i.val = k then val else idx i
private theorem bound_setIdx {k val n : Nat} {idx : Fin 9 → Nat}
    (hv : val < n) (hi : ∀ i : Fin 9, idx i < n) : ∀ i : Fin 9, setIdx k val idx i < n := by
  intro i; unfold setIdx; split; exact hv; exact hi i
private theorem mRS (s : Nat → V) (k val : Nat) (hk : k < 9) (idx : Fin 9 → Nat) :
    mkRegs9 s (setIdx k val idx) = regSetV k (s val) (mkRegs9 s idx) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
private theorem regGetV_mkRegs9 (s : Nat → V) (k : Nat) (hk : k < 9) (idx : Fin 9 → Nat) :
    regGetV k (mkRegs9 s idx) = s (idx ⟨k, hk⟩) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
private def fRR (p1 p2 : List Bool) (a b : Fin 9 → Nat) : Formula :=
  .all (.all (.all (.imp (fNot (fEmpty 2)) (.imp (fNot (fEmpty 1))
    (.imp (fFrameCodeV (bitsToNat p1) 2 (a 0 + 3) (a 1 + 3) (a 2 + 3) (a 3 + 3) (a 4 + 3) (a 5 + 3) (a 6 + 3) (a 7 + 3) (a 8 + 3) 1 0)
      (.ex (.ex (.ex (.and (fNot (fEmpty 2)) (.and (fNot (fEmpty 1))
        (.and (fFrameCodeV (bitsToNat p2) 2 (b 0 + 6) (b 1 + 6) (b 2 + 6) (b 3 + 6) (b 4 + 6) (b 5 + 6) (b 6 + 6) (b 7 + 6) (b 8 + 6) 1 0)
          (fInternalReach 3 0))))))))))))
private theorem bfRR (p1 p2 : List Bool) {a b : Fin 9 → Nat} {n : Nat}
    (ha : ∀ i : Fin 9, a i < n) (hb : ∀ i : Fin 9, b i < n) : Bound (fRR p1 p2 a b) n :=
  ⟨bound_fNot (bfE (by omega)), ⟨bound_fNot (bfE (by omega)),
    ⟨bfFC (by omega) (by have := ha 0; omega) (by have := ha 1; omega) (by have := ha 2; omega)
      (by have := ha 3; omega) (by have := ha 4; omega) (by have := ha 5; omega) (by have := ha 6; omega)
      (by have := ha 7; omega) (by have := ha 8; omega) (by omega) (by omega),
     ⟨bound_fNot (bfE (by omega)), ⟨bound_fNot (bfE (by omega)),
      ⟨bfFC (by omega) (by have := hb 0; omega) (by have := hb 1; omega) (by have := hb 2; omega)
        (by have := hb 3; omega) (by have := hb 4; omega) (by have := hb 5; omega) (by have := hb 6; omega)
        (by have := hb 7; omega) (by have := hb 8; omega) (by omega) (by omega),
       bound_fInternalReach (by omega) (by omega)⟩⟩⟩⟩⟩⟩
private theorem efRR
    (p1 p2 : List Bool) (a b : Fin 9 → Nat) (s : Nat → V) :
    eval E (fRR p1 p2 a b) s ↔ RR E p1 (mkRegs9 s a) p2 (mkRegs9 s b) := by
  constructor
  · intro h m t code hm ht hfc
    obtain ⟨m', t', code', hm', ht', hfc', hr⟩ :=
      h m t code hm ht ((efFC _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hfc)
    exact ⟨m', t', code', hm', ht', (efFC _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hfc',
      (eval_fInternalReach _ _ _).mp hr⟩
  · intro h m t code hm ht hfc
    obtain ⟨m', t', code', hm', ht', hfc', hr⟩ :=
      h m t code hm ht ((efFC _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hfc)
    exact ⟨m', t', code', hm', ht', (efFC _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr hfc',
      (eval_fInternalReach _ _ _).mpr hr⟩
attribute [irreducible] fRR
private def fR9N (a : Fin 9 → Nat) : Formula :=
  .and (fNatObject (a 0)) (.and (fNatObject (a 1)) (.and (fNatObject (a 2))
    (.and (fNatObject (a 3)) (.and (fNatObject (a 4)) (.and (fNatObject (a 5))
      (.and (fNatObject (a 6)) (.and (fNatObject (a 7)) (fNatObject (a 8)))))))))
private theorem bfR9N {a : Fin 9 → Nat} {n : Nat} (ha : ∀ i : Fin 9, a i < n) :
    Bound (fR9N a) n :=
  ⟨bfNO (ha 0), ⟨bfNO (ha 1), ⟨bfNO (ha 2),
    ⟨bfNO (ha 3), ⟨bfNO (ha 4), ⟨bfNO (ha 5),
      ⟨bfNO (ha 6), ⟨bfNO (ha 7), bfNO (ha 8)⟩⟩⟩⟩⟩⟩⟩⟩
private theorem efR9N (a : Fin 9 → Nat) (s : Nat → V) :
    eval E (fR9N a) s ↔ R9N E (mkRegs9 s a) :=
  ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨(efNO _ _).mp h0, (efNO _ _).mp h1, (efNO _ _).mp h2,
     (efNO _ _).mp h3, (efNO _ _).mp h4, (efNO _ _).mp h5,
     (efNO _ _).mp h6, (efNO _ _).mp h7, (efNO _ _).mp h8⟩,
   fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨(efNO _ _).mpr h0, (efNO _ _).mpr h1, (efNO _ _).mpr h2,
     (efNO _ _).mpr h3, (efNO _ _).mpr h4, (efNO _ _).mpr h5,
     (efNO _ _).mpr h6, (efNO _ _).mpr h7, (efNO _ _).mpr h8⟩⟩
private def pR9 (s : Nat → V) (rs : R9 V) : Nat → V :=
  pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue (pushValue s rs.r0) rs.r1) rs.r2) rs.r3) rs.r4) rs.r5) rs.r6) rs.r7) rs.r8
private theorem a9e (f : Formula) (s : Nat → V) :
    eval E (.all (.all (.all (.all (.all (.all (.all (.all (.all f))))))))) s ↔
      ∀ (rs : R9 V), eval E f (pR9 s rs) := by
  constructor
  · intro h ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; exact h r0 r1 r2 r3 r4 r5 r6 r7 r8
  · intro h r0 r1 r2 r3 r4 r5 r6 r7 r8; exact h ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩
private def idx9 (off : Nat) : Fin 9 → Nat := fun i => off + (8 - i.val)
private theorem mR0 (s : Nat → V) (rs : R9 V) :
    mkRegs9 (pR9 s rs) (idx9 0) = rs := by
  rcases rs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; rfl
private theorem mR1 (s : Nat → V) (rs : R9 V) (x : V) :
    mkRegs9 (pushValue (pR9 s rs) x) (idx9 1) = rs := by
  rcases rs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; rfl
private theorem mR2 (s : Nat → V) (rs : R9 V) (x y : V) :
    mkRegs9 (pushValue (pushValue (pR9 s rs) x) y) (idx9 2) = rs := by
  rcases rs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; rfl
private theorem mR4 (s : Nat → V) (rs : R9 V) (a b c d : V) :
    mkRegs9 (pushValue (pushValue (pushValue (pushValue (pR9 s rs) a) b) c) d) (idx9 4) = rs := by
  rcases rs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; rfl
private theorem pR0 (s : Nat → V) (rs : R9 V) {k : Nat} (hk : k < 9) :
    pR9 s rs (idx9 0 ⟨k, hk⟩) = regGetV k rs := by
  rw [← regGetV_mkRegs9 (pR9 s rs) k hk (idx9 0), mR0]
private theorem pR1 (s : Nat → V) (rs : R9 V) (x : V) {k : Nat} (hk : k < 9) :
    pushValue (pR9 s rs) x (idx9 1 ⟨k, hk⟩) = regGetV k rs := by
  rw [← regGetV_mkRegs9 (pushValue (pR9 s rs) x) k hk (idx9 1), mR1]
private theorem pR2 (s : Nat → V) (rs : R9 V) (x y : V) {k : Nat} (hk : k < 9) :
    pushValue (pushValue (pR9 s rs) x) y (idx9 2 ⟨k, hk⟩) = regGetV k rs := by
  rw [← regGetV_mkRegs9 (pushValue (pushValue (pR9 s rs) x) y) k hk (idx9 2), mR2]
private theorem pR4 (s : Nat → V) (rs : R9 V) (a b c d : V) {k : Nat} (hk : k < 9) :
    pushValue (pushValue (pushValue (pushValue (pR9 s rs) a) b) c) d (idx9 4 ⟨k, hk⟩) = regGetV k rs := by
  rw [← regGetV_mkRegs9 (pushValue (pushValue (pushValue (pushValue (pR9 s rs) a) b) c) d) k hk (idx9 4), mR4]
private theorem idx9_lt (off n : Nat) (h : off + 8 < n) : ∀ i : Fin 9, idx9 off i < n := by
  intro i; unfold idx9; omega
private theorem regs9_ext {a b : R9 V} (h : ∀ k < 9, regGetV k a = regGetV k b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
  have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
  dsimp only [regGetV] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7; subst h8; rfl
private theorem rgS {k : Nat} (hk : k < 9) (v : V) (rs : R9 V) :
    regGetV k (regSetV k v rs) = v := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
private theorem rgN {j k : Nat} (hj : j < 9) (hk : k < 9) (hne : j ≠ k) (v : V) (rs : R9 V) :
    regGetV j (regSetV k v rs) = regGetV j rs := by
  match j, hj, k, hk with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ | 4, _, 4, _
  | 5, _, 5, _ | 6, _, 6, _ | 7, _, 7, _ | 8, _, 8, _ => exact False.elim (hne rfl)
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _ | 0, _, 4, _ | 0, _, 5, _ | 0, _, 6, _ | 0, _, 7, _ | 0, _, 8, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _ | 1, _, 4, _ | 1, _, 5, _ | 1, _, 6, _ | 1, _, 7, _ | 1, _, 8, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _ | 2, _, 4, _ | 2, _, 5, _ | 2, _, 6, _ | 2, _, 7, _ | 2, _, 8, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 4, _ | 3, _, 5, _ | 3, _, 6, _ | 3, _, 7, _ | 3, _, 8, _
  | 4, _, 0, _ | 4, _, 1, _ | 4, _, 2, _ | 4, _, 3, _ | 4, _, 5, _ | 4, _, 6, _ | 4, _, 7, _ | 4, _, 8, _
  | 5, _, 0, _ | 5, _, 1, _ | 5, _, 2, _ | 5, _, 3, _ | 5, _, 4, _ | 5, _, 6, _ | 5, _, 7, _ | 5, _, 8, _
  | 6, _, 0, _ | 6, _, 1, _ | 6, _, 2, _ | 6, _, 3, _ | 6, _, 4, _ | 6, _, 5, _ | 6, _, 7, _ | 6, _, 8, _
  | 7, _, 0, _ | 7, _, 1, _ | 7, _, 2, _ | 7, _, 3, _ | 7, _, 4, _ | 7, _, 5, _ | 7, _, 6, _ | 7, _, 8, _
  | 8, _, 0, _ | 8, _, 1, _ | 8, _, 2, _ | 8, _, 3, _ | 8, _, 4, _ | 8, _, 5, _ | 8, _, 6, _ | 8, _, 7, _ => rfl
private theorem rsS {k : Nat} (hk : k < 9) (v₁ v₂ : V) (rs : R9 V) :
    regSetV k v₂ (regSetV k v₁ rs) = regSetV k v₂ rs := by
  apply regs9_ext; intro j hj
  by_cases hjk : j = k
  · subst hjk; rw [rgS hj, rgS hj]
  · rw [rgN hj hk hjk, rgN hj hk hjk, rgN hj hk hjk]
private theorem rsC {j k : Nat} (hj : j < 9) (hk : k < 9) (hne : j ≠ k)
    (v₁ v₂ : V) (rs : R9 V) :
    regSetV j v₁ (regSetV k v₂ rs) = regSetV k v₂ (regSetV j v₁ rs) := by
  apply regs9_ext; intro i hi
  by_cases hij : i = j
  · subst hij; rw [rgS hi, rgN hi hk hne, rgS hi]
  · by_cases hik : i = k
    · subst hik; rw [rgN hi hj hij, rgS hi, rgS hi]
    · rw [rgN hi hj hij, rgN hi hk hik,
        rgN hi hk hik, rgN hi hj hij]
private theorem rsG {k : Nat} (hk : k < 9) (rs : R9 V) :
    regSetV k (regGetV k rs) rs = rs := by
  apply regs9_ext; intro j hj
  by_cases hjk : j = k
  · subst hjk; rw [rgS hj]
  · rw [rgN hj hk hjk]
private theorem r9G {k : Nat} (hk : k < 9) {rs : R9 V} (h : R9N E rs) :
    NO E (regGetV k rs) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  match k, hk with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3 | 4, _ => exact h4
  | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7 | 8, _ => exact h8
private theorem r9S {k : Nat} (hk : k < 9) {rs : R9 V} {v : V}
    (h : R9N E rs) (hv : NO E v) : R9N E (regSetV k v rs) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  match k, hk with
  | 0, _ => exact ⟨hv, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | 1, _ => exact ⟨h0, hv, h2, h3, h4, h5, h6, h7, h8⟩
  | 2, _ => exact ⟨h0, h1, hv, h3, h4, h5, h6, h7, h8⟩
  | 3, _ => exact ⟨h0, h1, h2, hv, h4, h5, h6, h7, h8⟩
  | 4, _ => exact ⟨h0, h1, h2, h3, hv, h5, h6, h7, h8⟩
  | 5, _ => exact ⟨h0, h1, h2, h3, h4, hv, h6, h7, h8⟩
  | 6, _ => exact ⟨h0, h1, h2, h3, h4, h5, hv, h7, h8⟩
  | 7, _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, hv, h8⟩
  | 8, _ => exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, hv⟩
private theorem gS {k : Nat} (v : V) (rs : R9 V) (hk : k < 9 := by omega) : regGetV k (regSetV k v rs) = v := rgS hk v rs
private theorem gN {j k : Nat} (v : V) (rs : R9 V) (hj : j < 9 := by omega) (hk : k < 9 := by omega) (h : j ≠ k := by decide) : regGetV j (regSetV k v rs) = regGetV j rs := rgN hj hk h v rs
private theorem sS {k : Nat} (v₁ v₂ : V) (rs : R9 V) (hk : k < 9 := by omega) : regSetV k v₂ (regSetV k v₁ rs) = regSetV k v₂ rs := rsS hk v₁ v₂ rs
private theorem sC {j k : Nat} (v₁ v₂ : V) (rs : R9 V) (hj : j < 9 := by omega) (hk : k < 9 := by omega) (h : j ≠ k := by decide) : regSetV j v₁ (regSetV k v₂ rs) = regSetV k v₂ (regSetV j v₁ rs) := rsC hj hk h v₁ v₂ rs
private theorem rSelf {k : Nat} (rs : R9 V) (hk : k < 9 := by omega) : regSetV k (regGetV k rs) rs = rs := rsG hk rs
private theorem rG {k : Nat} {rs : R9 V} (h : R9N E rs) (hk : k < 9 := by omega) : NO E (regGetV k rs) := r9G hk h
private theorem rS {k : Nat} {rs : R9 V} {v : V} (h : R9N E rs) (hv : NO E v) (hk : k < 9 := by omega) : R9N E (regSetV k v rs) := r9S hk h hv
private theorem irT {c1 c2 c3 : V}
    (h12 : InternalReach E c1 c2) (h23 : InternalReach E c2 c3) : InternalReach E c1 c3 :=
  (internal_startup_and_linkedHalts V E hZFC.ne hZFC.m).2.1 c1 c2 c3 h12 h23
private theorem irR {c : V} (hc : NO E c) :
    InternalReach E c c := by
  obtain ⟨dom, hdom⟩ := exists_succ (zV : V)
  obtain ⟨f, hfun, hf0, hfat⟩ := functionOn_singleton (zE) hdom (a := c)
  exact ⟨zV, zN, hc, hc, zV, dom, f, zE,
    hdom, hfun, hf0, hf0, fun i x _ h => (hfat i x h).2 ▸ hc, fun i hi => False.elim (zE i hi)⟩
private theorem fcN {pref : Nat} {m : V} {rs : R9 V} {t code : V}
    (h : FrameCodeV E pref m rs t code) : NO E code := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, lr, _, hc2⟩
  exact hc2.2.2.1
private theorem regReachV_refl (p : List Bool) (rs : R9 V) :
    RR E p rs p rs := fun m t code hm ht hfc =>
  ⟨m, t, code, hm, ht, hfc, irR (fcN hfc)⟩
private theorem rT {p1 p2 p3 : List Bool} {rs1 rs2 rs3 : R9 V}
    (h12 : RR E p1 rs1 p2 rs2) (h23 : RR E p2 rs2 p3 rs3) : RR E p1 rs1 p3 rs3 := by
  intro m t code hm ht hfc
  obtain ⟨m1, t1, c1, hm1, ht1, hfc1, hr1⟩ := h12 m t code hm ht hfc
  obtain ⟨m2, t2, c2, hm2, ht2, hfc2, hr2⟩ := h23 m1 t1 c1 hm1 ht1 hfc1
  exact ⟨m2, t2, c2, hm2, ht2, hfc2, irT hr1 hr2⟩
private theorem regHaltsV_of_reach {p1 p2 : List Bool} {rs1 rs2 : R9 V}
    (hr : RR E p1 rs1 p2 rs2) (hh : RegHaltsV E p2 rs2) : RegHaltsV E p1 rs1 := by
  intro m t code hm ht hfc
  obtain ⟨m1, t1, c1, hm1, ht1, hfc1, hr1⟩ := hr m t code hm ht hfc
  rcases hh m1 t1 c1 hm1 ht1 hfc1 with ⟨c', cf, hr2, hc', hv', ht'⟩
  exact ⟨c', cf, irT hr1 hr2, hc', hv', ht'⟩
private theorem beqBits_sound : ∀ a b, beqBits a b = true → a = b
  | [], [], _ => rfl
  | true :: as, true :: bs, h => congrArg (true :: ·) (beqBits_sound as bs h)
  | false :: as, false :: bs, h => congrArg (false :: ·) (beqBits_sound as bs h)
  | [], _ :: _, h => by simp [beqBits] at h
  | _ :: _, [], h => by simp [beqBits] at h
  | true :: _, false :: _, h => by simp [beqBits] at h
  | false :: _, true :: _, h => by simp [beqBits] at h
private theorem natToBits_length : ∀ k n, (natToBits k n).length = k
  | 0, _ => rfl
  | k + 1, n => congrArg Nat.succ (natToBits_length k (n / 2))
private theorem pB_length (n : Nat) : (pB n).length = 42 := natToBits_length 42 n
private theorem bitsToNat_pB_0 : bitsToNat (pB 0) = 0 := rfl
private theorem bitsToNat_pB_1 : bitsToNat (pB 1) = 1 := rfl
private theorem rGoS (hRM : InternalRegMachine E) :
    ∀ fuel p, p.length = 42 →
      (resolveGoto fuel p).length = 42 ∧
      ∀ rs, R9N E rs → RR E p rs (resolveGoto fuel p) rs
  | 0, _, hlen => ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
  | fuel + 1, p, hlen => by
    unfold resolveGoto
    cases hd : decodeLBits p with
    | goto p' =>
      have hlen' : p'.length = 42 :=
        ((hRM p ⟨zV, zV, zV, zV, zV,
          zV, zV, zV, zV⟩ hlen
          ⟨zN, zN, zN, zN, zN,
           zN, zN, zN, zN⟩).1 p' hd).1
      obtain ⟨hlen'', hr⟩ := rGoS hRM fuel p' hlen'
      refine ⟨hlen'', fun rs hrs => ?_⟩
      exact rT ((hRM p rs hlen hrs).1 p' hd).2 (hr rs hrs)
    | inc _ _ => exact ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
    | dec _ _ _ => exact ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
    | halt => exact ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
    | fail => exact ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
private theorem rGS (hRM : InternalRegMachine E) :
    ∀ fuel a b, reachesGoto fuel a b = true → a.length = 42 →
      b.length = 42 ∧ ∀ rs, R9N E rs → RR E a rs b rs
  | 0, a, b, h, hlen => by
    have hab := beqBits_sound a b h; subst hab
    exact ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
  | fuel + 1, a, b, h, hlen => by
    unfold reachesGoto at h
    cases hb : beqBits a b with
    | true =>
      have hab := beqBits_sound a b hb; subst hab
      exact ⟨hlen, fun rs _ => regReachV_refl _ rs⟩
    | false =>
      rw [hb] at h; dsimp only at h
      cases hd : decodeLBits a with
      | goto a' =>
        rw [hd] at h
        have hlen' : a'.length = 42 :=
          ((hRM a ⟨zV, zV, zV, zV, zV,
            zV, zV, zV, zV⟩ hlen
            ⟨zN, zN, zN, zN, zN,
             zN, zN, zN, zN⟩).1 a' hd).1
        obtain ⟨hlenb, hr⟩ := rGS hRM fuel a' b h hlen'
        refine ⟨hlenb, fun rs hrs => ?_⟩
        exact rT ((hRM a rs hlen hrs).1 a' hd).2 (hr rs hrs)
      | inc _ _ => rw [hd] at h; contradiction
      | dec _ _ _ => rw [hd] at h; contradiction
      | halt => rw [hd] at h; contradiction
      | fail => rw [hd] at h; contradiction
private theorem rSI (hRM : InternalRegMachine E) :
    ∀ fuel p p0 k pn, resolveStep fuel p = some (p0, .inc k pn) → p.length = 42 →
      k < 9 ∧ p0.length = 42 ∧ pn.length = 42 ∧
      (∀ rs, R9N E rs → RR E p rs p0 rs) ∧
      (∀ rs, R9N E rs → RR E p0 rs pn (regSetV k (sV (regGetV k rs)) rs))
  | 0, _, _, _, _, h, _ => by simp [resolveStep] at h
  | fuel + 1, p, p0, k, pn, h, hlen => by
    unfold resolveStep at h
    cases hd : decodeLBits p with
    | goto p' =>
      rw [hd] at h
      have hlen' : p'.length = 42 :=
        ((hRM p ⟨zV, zV, zV, zV, zV,
          zV, zV, zV, zV⟩ hlen
          ⟨zN, zN, zN, zN, zN,
           zN, zN, zN, zN⟩).1 p' hd).1
      obtain ⟨hk, hl0, hln, hreach0, hinc⟩ := rSI hRM fuel p' p0 k pn h hlen'
      exact ⟨hk, hl0, hln, fun rs hrs => rT ((hRM p rs hlen hrs).1 p' hd).2 (hreach0 rs hrs), hinc⟩
    | inc k' pn' =>
      rw [hd] at h; injection h with h1
      have : p0 = p ∧ k = k' ∧ pn = pn' := by cases h1; exact ⟨rfl, rfl, rfl⟩
      rcases this with ⟨rfl, rfl, rfl⟩
      have h0 := (hRM p0 ⟨zV, zV, zV, zV, zV,
        zV, zV, zV, zV⟩ hlen
        ⟨zN, zN, zN, zN, zN,
         zN, zN, zN, zN⟩).2.1 k pn hd
      exact ⟨h0.1, hlen, h0.2.1, fun rs _ => regReachV_refl _ rs,
        fun rs hrs => ((hRM p0 rs hlen hrs).2.1 k pn hd).2.2 _ (sVS _)⟩
    | dec _ _ _ => simp [hd] at h
    | halt => simp [hd] at h
    | fail => simp [hd] at h
private theorem rSD (hRM : InternalRegMachine E) :
    ∀ fuel p p0 k pnz pz, resolveStep fuel p = some (p0, .dec k pnz pz) → p.length = 42 →
      k < 9 ∧ p0.length = 42 ∧ pnz.length = 42 ∧ pz.length = 42 ∧
      (∀ rs, R9N E rs → RR E p rs p0 rs) ∧
      (∀ rs v', R9N E rs → Succ E v' (regGetV k rs) → RR E p0 rs pnz (regSetV k v' rs)) ∧
      (∀ rs, R9N E rs → Empty E (regGetV k rs) → RR E p0 rs pz rs)
  | 0, _, _, _, _, _, h, _ => by simp [resolveStep] at h
  | fuel + 1, p, p0, k, pnz, pz, h, hlen => by
    unfold resolveStep at h
    cases hd : decodeLBits p with
    | goto p' =>
      rw [hd] at h
      have hlen' : p'.length = 42 :=
        ((hRM p ⟨zV, zV, zV, zV, zV,
          zV, zV, zV, zV⟩ hlen
          ⟨zN, zN, zN, zN, zN,
           zN, zN, zN, zN⟩).1 p' hd).1
      obtain ⟨hk, hl0, hlnz, hlz, hreach0, hnz, hz⟩ := rSD hRM fuel p' p0 k pnz pz h hlen'
      exact ⟨hk, hl0, hlnz, hlz, fun rs hrs => rT ((hRM p rs hlen hrs).1 p' hd).2 (hreach0 rs hrs), hnz, hz⟩
    | dec k' pnz' pz' =>
      rw [hd] at h; injection h with h1
      have : p0 = p ∧ k = k' ∧ pnz = pnz' ∧ pz = pz' := by cases h1; exact ⟨rfl, rfl, rfl, rfl⟩
      rcases this with ⟨rfl, rfl, rfl, rfl⟩
      have h0 := (hRM p0 ⟨zV, zV, zV, zV, zV,
        zV, zV, zV, zV⟩ hlen
        ⟨zN, zN, zN, zN, zN,
         zN, zN, zN, zN⟩).2.2.1 k pnz pz hd
      exact ⟨h0.1, hlen, h0.2.1, h0.2.2.1, fun rs _ => regReachV_refl _ rs,
        fun rs v' hrs hsv => ((hRM p0 rs hlen hrs).2.2.1 k pnz pz hd).2.2.2.1 v' hsv,
        fun rs hrs he => ((hRM p0 rs hlen hrs).2.2.1 k pnz pz hd).2.2.2.2 he⟩
    | inc _ _ => simp [hd] at h
    | halt => simp [hd] at h
    | fail => simp [hd] at h
private theorem cIS (hRM : InternalRegMachine E)
    {p pn : List Bool} {r : Nat} (h : chkInc p r = some pn) (hl : p.length = 42) :
    r < 9 ∧ pn.length = 42 ∧
    ∀ rs, R9N E rs → RR E p rs pn (regSetV r (sV (regGetV r rs)) rs) := by
  unfold chkInc at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | dec _ _ _ => simp [hs] at h
  | inc k pn' =>
    rw [hs] at h; dsimp only at h
    split at h
    · rename_i hkr; injection h with hpn; subst hpn
      have hk : k = r := Nat.eq_of_beq_eq_true hkr; subst hk
      obtain ⟨hr, _, hln, hr0, hinc⟩ := rSI hRM 25 p p0 k pn' hs hl
      exact ⟨hr, hln, fun rs hrs => rT (hr0 rs hrs) (hinc rs hrs)⟩
    · contradiction
private theorem chkIncN_sound (hRM : InternalRegMachine E) :
    ∀ k (p : List Bool) r (pn : List Bool), r < 9 → chkIncN k p r = some pn → p.length = 42 →
      pn.length = 42 ∧
      ∀ rs, R9N E rs → RR E p rs pn (regSetV r (aV (regGetV r rs) (nV k)) rs)
  | 0, p, r, pn, hr, h, hl => by
    unfold chkIncN at h; injection h with he; subst he
    refine ⟨hl, fun rs hrs => ?_⟩
    rw [show nV 0 = zV from rfl, aVz (r9G hr hrs), rsG hr rs]
    exact regReachV_refl p rs
  | k + 1, p, r, pn, hr, h, hl => by
    unfold chkIncN at h
    cases h1 : chkInc p r with
    | none => simp [h1] at h
    | some p1 =>
    rw [h1] at h; dsimp only at h
    obtain ⟨_, hl1, hs1⟩ := cIS hRM h1 hl
    obtain ⟨hln, hsn⟩ := chkIncN_sound hRM k p1 r pn hr h hl1
    refine ⟨hln, fun rs hrs => ?_⟩
    have hrN := r9G hr hrs
    have r1 := hs1 rs hrs
    have rs1N : R9N E (regSetV r (sV (regGetV r rs)) rs) :=
      r9S hr hrs (sVN hrN)
    have r2 := hsn _ rs1N
    rw [rgS hr, rsS hr,
      saV hrN (nV k) (nVN k),
      ← aVs hrN (nVN k)] at r2
    exact rT r1 r2
private theorem cZS (hRM : InternalRegMachine E)
    {p pz : List Bool} {r : Nat} (h : chkZero p r = some pz) (hl : p.length = 42) :
    r < 9 ∧ pz.length = 42 ∧
    ∀ rs, R9N E rs → RR E p rs pz (regSetV r (zV) rs) := by
  unfold chkZero at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz' =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hcond; injection h with hpz; subst hpz
    have ⟨hkr, hpnz⟩ := Bool.and_eq_true_iff.mp hcond
    have hk : k = r := Nat.eq_of_beq_eq_true hkr; subst hk
    obtain ⟨hr, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 k pnz pz' hs hl
    obtain ⟨_, hgo⟩ := rGS hRM 25 pnz p0 hpnz hlnz
    let body : Formula :=
      .all (.all (.all (.all (.all (.all (.all (.all (.all
        (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨k, hr⟩) 9)
          (fRR p0 pz' (idx9 0) (setIdx k 10 (idx9 0)))))))))))))
    have hB : Bound body 2 :=
      ⟨bfR9N (idx9_lt 0 11 (by omega)),
        ⟨⟨by unfold idx9; omega, by omega⟩,
         bfRR p0 pz' (idx9_lt 0 11 (by omega)) (bound_setIdx (by omega) (idx9_lt 0 11 (by omega)))⟩⟩
    have hind := omInd 1 body hB (fun _ => (zV : V))
      (fun z hz => (a9e _ _).mpr fun rs hrs hv => by
        have hrs' : R9N E rs := by
          have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
        have hv' : regGetV k rs = z := by
          dsimp only [eval] at hv; rwa [pR0] at hv
        apply (efRR p0 pz' _ _ _).mpr
        rw [mRS _ k 10 hr (idx9 0), mR0]
        have hzeq : z = zV := emU hz (zE)
        have hrz : regSetV k (zV) rs = rs := by rw [← hzeq, ← hv', rsG hr]
        change RR E p0 rs pz' (regSetV k (zV) rs)
        rw [hrz]; exact hzr rs hrs' (hv'.symm ▸ hz))
      (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hvk => by
        have hrs' : R9N E rs := by
          have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
        have hvk' : regGetV k rs = v' := by
          dsimp only [eval] at hvk; rwa [pR0] at hvk
        apply (efRR p0 pz' _ _ _).mpr
        rw [mRS _ k 10 hr (idx9 0), mR0]
        change RR E p0 rs pz' (regSetV k (zV) rs)
        let rs1 := regSetV k v rs
        have hrs1 : R9N E rs1 := r9S hr hrs' hv
        have r1 := hnz rs v hrs' (hvk'.symm ▸ hvv')
        have r2 := hgo rs1 hrs1
        have ih' := (a9e _ _).mp ih rs1
          ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs1))
          (by dsimp only [eval]; rw [pR0]; exact rgS hr v rs)
        have r3 := (efRR p0 pz' _ _ _).mp ih'
        rw [mRS _ k 10 hr (idx9 0), mR0] at r3
        change RR E p0 rs1 pz' (regSetV k (zV) rs1) at r3
        rw [rsS hr] at r3
        exact rT (rT r1 r2) r3)
    refine ⟨hr, hlz, fun rs hrs => ?_⟩
    have h1 := (a9e _ _).mp (hind (regGetV k rs) (r9G hr hrs)) rs
      ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
      (by dsimp only [eval]; rw [pR0]; rfl)
    have h2 := (efRR p0 pz' _ _ _).mp h1
    rw [mRS _ k 10 hr (idx9 0), mR0] at h2
    exact rT (hr0 rs hrs) h2
  · contradiction
private theorem cMS (hRM : InternalRegMachine E)
    {p pz : List Bool} {dst src : Nat} (hne : dst ≠ src)
    (h : chkMove p dst src = some pz) (hl : p.length = 42) :
    dst < 9 ∧ src < 9 ∧ pz.length = 42 ∧
    ∀ rs, R9N E rs →
      RR E p rs pz (regSetV src (zV) (regSetV dst (aV (regGetV dst rs) (regGetV src rs)) rs)) := by
  unfold chkMove at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz' =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hks
    have hk : k = src := Nat.eq_of_beq_eq_true hks; subst hk
    cases hi : chkInc pnz dst with
    | none => simp [hi] at h
    | some p2 =>
    rw [hi] at h; dsimp only at h
    split at h
    · rename_i hp2; injection h with hpz; subst hpz
      obtain ⟨hsrc, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 k pnz pz' hs hl
      obtain ⟨hdst, hl2, hinc⟩ := cIS hRM hi hlnz
      obtain ⟨_, hgo⟩ := rGS hRM 25 p2 p0 hp2 hl2
      let body : Formula :=
        .all (.all (.all (.all (.all (.all (.all (.all (.all
          (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨k, hsrc⟩) 9)
            (.all (.imp (fAdd (idx9 1 ⟨dst, hdst⟩) 10 0)
              (fRR p0 pz' (idx9 1) (setIdx k 11 (setIdx dst 0 (idx9 1))))))))))))))))
      have hB : Bound body 2 :=
        ⟨bfR9N (idx9_lt 0 11 (by omega)),
          ⟨⟨by unfold idx9; omega, by omega⟩,
           ⟨bfA (by unfold idx9; omega) (by omega) (by omega),
            bfRR p0 pz' (idx9_lt 1 12 (by omega))
              (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 1 12 (by omega))))⟩⟩⟩
      have hind := omInd 1 body hB (fun _ => (zV : V))
        (fun z hz => (a9e _ _).mpr fun rs hrs hvk sum hsum => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hvk' : regGetV k rs = z := by
            dsimp only [eval] at hvk; rwa [pR0] at hvk
          have hsum' : Add E (regGetV dst rs) z sum := by
            have h1 := (efA _ _ _ _).mp hsum; rwa [pR1] at h1
          have hzeq := emU hz (zE)
          have hsumeq : sum = regGetV dst rs := adU hsum' (adZ (r9G hdst hrs') hz)
          apply (efRR p0 pz' _ _ _).mpr
          rw [mRS _ k 11 hsrc, mRS _ dst 0 hdst, mR1]
          change RR E p0 rs pz' (regSetV k (zV) (regSetV dst sum rs))
          rw [hsumeq, rsG hdst, ← hzeq, ← hvk', rsG hsrc]
          exact hzr rs hrs' (hvk'.symm ▸ hz))
        (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hvk sum hsum => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hvk' : regGetV k rs = v' := by
            dsimp only [eval] at hvk; rwa [pR0] at hvk
          have hsum' : Add E (regGetV dst rs) v' sum := by
            have h1 := (efA _ _ _ _).mp hsum; rwa [pR1] at h1
          have hv'eq := suU hvv' (sVS v)
          have hsumeq : sum = aV (regGetV dst rs) (sV v) :=
            (aIff (r9G hdst hrs') (sVN hv)).mp (hv'eq ▸ hsum')
          apply (efRR p0 pz' _ _ _).mpr
          rw [mRS _ k 11 hsrc, mRS _ dst 0 hdst, mR1]
          change RR E p0 rs pz' (regSetV k (zV) (regSetV dst sum rs))
          let rs1 := regSetV k v rs
          have hrs1 : R9N E rs1 := r9S hsrc hrs' hv
          have r1 := hnz rs v hrs' (hvk'.symm ▸ hvv')
          have r2 := hinc rs1 hrs1
          let rs2 := regSetV dst (sV (regGetV dst rs1)) rs1
          have hrs2 : R9N E rs2 := r9S hdst hrs1 (sVN (r9G hdst hrs1))
          have rg := hgo rs2 hrs2
          have hgk2 : regGetV k rs2 = v := by
            rw [rgN hsrc hdst (Ne.symm hne), rgS hsrc]
          have hgd2 : regGetV dst rs2 = sV (regGetV dst rs) := by
            rw [rgS hdst, rgN hdst hsrc hne]
          have hsum2 : Add E (regGetV dst rs2) v sum := by
            rw [hgd2, hsumeq, aVs (r9G hdst hrs') hv, ← saV (r9G hdst hrs') v hv]
            exact aVS (sVN (r9G hdst hrs')) hv
          have ih' := (a9e _ _).mp ih rs2
            ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs2))
            (by dsimp only [eval]; rw [pR0]; exact hgk2)
            sum ((efA _ _ _ _).mpr (by rw [pR1]; exact hsum2))
          have r3 := (efRR p0 pz' _ _ _).mp ih'
          rw [mRS _ k 11 hsrc, mRS _ dst 0 hdst, mR1] at r3
          change RR E p0 rs2 pz' (regSetV k (zV) (regSetV dst sum rs2)) at r3
          have hnorm : regSetV k (zV) (regSetV dst sum rs2) =
              regSetV k (zV) (regSetV dst sum rs) := by
            dsimp only [rs2, rs1]
            rw [rsS hdst, rsC hsrc hdst (Ne.symm hne),
              rsS hsrc, rsC hdst hsrc hne]
          rw [hnorm] at r3
          exact rT (rT (rT r1 r2) rg) r3)
      refine ⟨hdst, hsrc, hlz, fun rs hrs => ?_⟩
      let sum := aV (regGetV dst rs) (regGetV k rs)
      have h1 := (a9e _ _).mp (hind (regGetV k rs) (r9G hsrc hrs)) rs
        ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
        (by dsimp only [eval]; rw [pR0]; rfl)
        sum ((efA _ _ _ _).mpr (by rw [pR1]; exact aVS (r9G hdst hrs) (r9G hsrc hrs)))
      have h2 := (efRR p0 pz' _ _ _).mp h1
      rw [mRS _ k 11 hsrc, mRS _ dst 0 hdst, mR1] at h2
      exact rT (hr0 rs hrs) h2
    · contradiction
  · contradiction
private theorem cL2S (hRM : InternalRegMachine E)
    {p pz : List Bool} {src d1 d2 : Nat} (h1 : d1 ≠ src) (h2 : d2 ≠ src) (h12 : d1 ≠ d2)
    (h : chkLin2 p src d1 d2 = some pz) (hl : p.length = 42) :
    src < 9 ∧ d1 < 9 ∧ d2 < 9 ∧ pz.length = 42 ∧
    ∀ rs, R9N E rs →
      RR E p rs pz
        (regSetV src (zV)
          (regSetV d2 (aV (regGetV d2 rs) (regGetV src rs))
            (regSetV d1 (aV (regGetV d1 rs) (regGetV src rs)) rs))) := by
  unfold chkLin2 at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz' =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hks
    have hk : k = src := Nat.eq_of_beq_eq_true hks; subst hk
    obtain ⟨hsrc, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 k pnz pz' hs hl
    cases hs1 : resolveStep 25 pnz with
    | none => simp [hs1] at h
    | some res1 =>
    rcases res1 with ⟨p1_0, ins1⟩
    cases ins1 with
    | dec _ _ _ => simp [hs1] at h
    | inc k1 p1 =>
      rw [hs1] at h; dsimp only at h
      obtain ⟨hk1, _, hl1, hr1_0, hinc1⟩ := rSI hRM 25 pnz p1_0 k1 p1 hs1 hlnz
      have hbody : d1 < 9 ∧ d2 < 9 ∧ pz = pz' ∧
          ∀ rs1, R9N E rs1 →
            RR E pnz rs1 p0
              (regSetV d2 (sV (regGetV d2 rs1)) (regSetV d1 (sV (regGetV d1 rs1)) rs1)) := by
        split at h
        · rename_i hk1d1
          have he1 : k1 = d1 := Nat.eq_of_beq_eq_true hk1d1; subst he1
          cases hb : chkInc p1 d2 with
          | none => simp [hb] at h
          | some p2 =>
          rw [hb] at h; dsimp only at h
          split at h
          · rename_i hp2; injection h with hpz
            obtain ⟨hd2, hl2, hib⟩ := cIS hRM hb hl1
            obtain ⟨_, hgo⟩ := rGS hRM 25 p2 p0 hp2 hl2
            refine ⟨hk1, hd2, hpz.symm, fun rs1 hrs1 => ?_⟩
            have r1 := rT (hr1_0 rs1 hrs1) (hinc1 rs1 hrs1)
            let rs1' := regSetV k1 (sV (regGetV k1 rs1)) rs1
            have hrs1' : R9N E rs1' := r9S hk1 hrs1 (sVN (r9G hk1 hrs1))
            have r2 := hib rs1' hrs1'
            rw [rgN hd2 hk1 (Ne.symm h12)] at r2
            have hrs1'' : R9N E (regSetV d2 (sV (regGetV d2 rs1)) rs1') :=
              r9S hd2 hrs1' (sVN (r9G hd2 hrs1))
            exact rT (rT r1 r2) (hgo _ hrs1'')
          · contradiction
        · split at h
          · rename_i _ hk1d2
            have he2 : k1 = d2 := Nat.eq_of_beq_eq_true hk1d2; subst he2
            cases hb : chkInc p1 d1 with
            | none => simp [hb] at h
            | some p2 =>
            rw [hb] at h; dsimp only at h
            split at h
            · rename_i hp2; injection h with hpz
              obtain ⟨hd1, hl2, hib⟩ := cIS hRM hb hl1
              obtain ⟨_, hgo⟩ := rGS hRM 25 p2 p0 hp2 hl2
              refine ⟨hd1, hk1, hpz.symm, fun rs1 hrs1 => ?_⟩
              have r1 := rT (hr1_0 rs1 hrs1) (hinc1 rs1 hrs1)
              let rs1' := regSetV k1 (sV (regGetV k1 rs1)) rs1
              have hrs1' : R9N E rs1' := r9S hk1 hrs1 (sVN (r9G hk1 hrs1))
              have r2 := hib rs1' hrs1'
              rw [rgN hd1 hk1 h12] at r2
              have hrs1'' : R9N E (regSetV d1 (sV (regGetV d1 rs1)) rs1') :=
                r9S hd1 hrs1' (sVN (r9G hd1 hrs1))
              have r12 := rT (rT r1 r2) (hgo _ hrs1'')
              rwa [rsC hd1 hk1 h12] at r12
            · contradiction
          · contradiction
      obtain ⟨hd1, hd2, rfl, hstepBody⟩ := hbody
      let body : Formula :=
        .all (.all (.all (.all (.all (.all (.all (.all (.all
          (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨k, hsrc⟩) 9)
            (.all (.all (.imp (fAdd (idx9 2 ⟨d1, hd1⟩) 11 1) (.imp (fAdd (idx9 2 ⟨d2, hd2⟩) 11 0)
              (fRR p0 pz (idx9 2) (setIdx k 12 (setIdx d2 0 (setIdx d1 1 (idx9 2)))))))))))))))))))
      have hB : Bound body 2 :=
        ⟨bfR9N (idx9_lt 0 11 (by omega)),
          ⟨⟨by unfold idx9; omega, by omega⟩,
           ⟨bfA (by unfold idx9; omega) (by omega) (by omega),
            ⟨bfA (by unfold idx9; omega) (by omega) (by omega),
             bfRR p0 pz (idx9_lt 2 13 (by omega))
               (bound_setIdx (by omega) (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 2 13 (by omega)))))⟩⟩⟩⟩
      have hind := omInd 1 body hB (fun _ => (zV : V))
        (fun z hz => (a9e _ _).mpr fun rs hrs hvk s1 s2 hs1 hs2 => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hvk' : regGetV k rs = z := by
            dsimp only [eval] at hvk; rwa [pR0] at hvk
          have hs1' : Add E (regGetV d1 rs) z s1 := by
            have h1 := (efA _ _ _ _).mp hs1; rwa [pR2] at h1
          have hs2' : Add E (regGetV d2 rs) z s2 := by
            have h1 := (efA _ _ _ _).mp hs2; rwa [pR2] at h1
          have hzeq := emU hz (zE)
          have hs1eq : s1 = regGetV d1 rs := adU hs1' (adZ (r9G hd1 hrs') hz)
          have hs2eq : s2 = regGetV d2 rs := adU hs2' (adZ (r9G hd2 hrs') hz)
          apply (efRR p0 pz _ _ _).mpr
          rw [mRS _ k 12 hsrc, mRS _ d2 0 hd2, mRS _ d1 1 hd1, mR2]
          change RR E p0 rs pz (regSetV k (zV) (regSetV d2 s2 (regSetV d1 s1 rs)))
          rw [hs1eq, rsG hd1, hs2eq, rsG hd2, ← hzeq, ← hvk', rsG hsrc]
          exact hzr rs hrs' (hvk'.symm ▸ hz))
        (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hvk s1 s2 hs1 hs2 => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hvk' : regGetV k rs = v' := by
            dsimp only [eval] at hvk; rwa [pR0] at hvk
          have hs1' : Add E (regGetV d1 rs) v' s1 := by
            have h1 := (efA _ _ _ _).mp hs1; rwa [pR2] at h1
          have hs2' : Add E (regGetV d2 rs) v' s2 := by
            have h1 := (efA _ _ _ _).mp hs2; rwa [pR2] at h1
          have hv'eq := suU hvv' (sVS v)
          have hs1eq : s1 = aV (regGetV d1 rs) (sV v) :=
            (aIff (r9G hd1 hrs') (sVN hv)).mp (hv'eq ▸ hs1')
          have hs2eq : s2 = aV (regGetV d2 rs) (sV v) :=
            (aIff (r9G hd2 hrs') (sVN hv)).mp (hv'eq ▸ hs2')
          apply (efRR p0 pz _ _ _).mpr
          rw [mRS _ k 12 hsrc, mRS _ d2 0 hd2, mRS _ d1 1 hd1, mR2]
          change RR E p0 rs pz (regSetV k (zV) (regSetV d2 s2 (regSetV d1 s1 rs)))
          let rs1 := regSetV k v rs
          have hrs1 : R9N E rs1 := r9S hsrc hrs' hv
          have r1 := hnz rs v hrs' (hvk'.symm ▸ hvv')
          have r2 := hstepBody rs1 hrs1
          let rs2 := regSetV d2 (sV (regGetV d2 rs1)) (regSetV d1 (sV (regGetV d1 rs1)) rs1)
          have hrs2 : R9N E rs2 :=
            r9S hd2 (r9S hd1 hrs1 (sVN (r9G hd1 hrs1)))
              (sVN (r9G hd2 hrs1))
          have hgk2 : regGetV k rs2 = v := by
            rw [rgN hsrc hd2 (Ne.symm h2), rgN hsrc hd1 (Ne.symm h1), rgS hsrc]
          have hgd1 : regGetV d1 rs2 = sV (regGetV d1 rs) := by
            rw [rgN hd1 hd2 h12, rgS hd1, rgN hd1 hsrc h1]
          have hgd2 : regGetV d2 rs2 = sV (regGetV d2 rs) := by
            rw [rgS hd2, rgN hd2 hsrc h2]
          have hs1_2 : Add E (regGetV d1 rs2) v s1 := by
            rw [hgd1, hs1eq, aVs (r9G hd1 hrs') hv, ← saV (r9G hd1 hrs') v hv]
            exact aVS (sVN (r9G hd1 hrs')) hv
          have hs2_2 : Add E (regGetV d2 rs2) v s2 := by
            rw [hgd2, hs2eq, aVs (r9G hd2 hrs') hv, ← saV (r9G hd2 hrs') v hv]
            exact aVS (sVN (r9G hd2 hrs')) hv
          have ih' := (a9e _ _).mp ih rs2
            ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs2))
            (by dsimp only [eval]; rw [pR0]; exact hgk2)
            s1 s2
            ((efA _ _ _ _).mpr (by rw [pR2]; exact hs1_2))
            ((efA _ _ _ _).mpr (by rw [pR2]; exact hs2_2))
          have r3 := (efRR p0 pz _ _ _).mp ih'
          rw [mRS _ k 12 hsrc, mRS _ d2 0 hd2, mRS _ d1 1 hd1, mR2] at r3
          change RR E p0 rs2 pz (regSetV k (zV) (regSetV d2 s2 (regSetV d1 s1 rs2))) at r3
          have hnorm : regSetV k (zV) (regSetV d2 s2 (regSetV d1 s1 rs2)) =
              regSetV k (zV) (regSetV d2 s2 (regSetV d1 s1 rs)) := by
            dsimp only [rs2, rs1]
            rw [rsC hd1 hd2 h12, rsS hd1, rsS hd2,
              rsC hd1 hsrc h1, rsC hd2 hsrc h2, rsS hsrc]
          rw [hnorm] at r3
          exact rT (rT r1 r2) r3)
      refine ⟨hsrc, hd1, hd2, hlz, fun rs hrs => ?_⟩
      let s1 := aV (regGetV d1 rs) (regGetV k rs)
      let s2 := aV (regGetV d2 rs) (regGetV k rs)
      have ih0 := (a9e _ _).mp (hind (regGetV k rs) (r9G hsrc hrs)) rs
        ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
        (by dsimp only [eval]; rw [pR0]; rfl)
        s1 s2
        ((efA _ _ _ _).mpr (by rw [pR2]; exact aVS (r9G hd1 hrs) (r9G hsrc hrs)))
        ((efA _ _ _ _).mpr (by rw [pR2]; exact aVS (r9G hd2 hrs) (r9G hsrc hrs)))
      have r3 := (efRR p0 pz _ _ _).mp ih0
      rw [mRS _ k 12 hsrc, mRS _ d2 0 hd2, mRS _ d1 1 hd1, mR2] at r3
      exact rT (hr0 rs hrs) r3
  · contradiction
private theorem cL4S (hRM : InternalRegMachine E)
    {p pz : List Bool} {dst src : Nat} (hne : dst ≠ src) (hdst : dst < 9)
    (h : chkLin4 p dst src = some pz) (hl : p.length = 42) :
    src < 9 ∧ pz.length = 42 ∧
    ∀ rs, R9N E rs →
      RR E p rs pz
        (regSetV src (zV)
          (regSetV dst (aV (regGetV dst rs) (mV (nV 4) (regGetV src rs))) rs)) := by
  unfold chkLin4 at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz' =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hks
    have hk : k = src := Nat.eq_of_beq_eq_true hks; subst hk
    cases hi : chkIncN 4 pnz dst with
    | none => simp [hi] at h
    | some p2 =>
    rw [hi] at h; dsimp only at h
    split at h
    · rename_i hp2; injection h with hpz; subst hpz
      obtain ⟨hsrc, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 k pnz pz' hs hl
      obtain ⟨hl2, hinc4⟩ := chkIncN_sound hRM 4 pnz dst p2 hdst hi hlnz
      obtain ⟨_, hgo⟩ := rGS hRM 25 p2 p0 hp2 hl2
      let body : Formula :=
        .all (.all (.all (.all (.all (.all (.all (.all (.all
          (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨k, hsrc⟩) 9)
            (.all (.all (.imp (fMul 13 11 1) (.imp (fAdd (idx9 2 ⟨dst, hdst⟩) 1 0)
              (fRR p0 pz' (idx9 2) (setIdx k 12 (setIdx dst 0 (idx9 2))))))))))))))))))
      let env : Nat → V := fun i => if i = 0 then zV else nV 4
      have hB : Bound body 3 :=
        ⟨bfR9N (idx9_lt 0 12 (by omega)),
          ⟨⟨by unfold idx9; omega, by omega⟩,
           ⟨bfM (by omega) (by omega) (by omega),
            ⟨bfA (by unfold idx9; omega) (by omega) (by omega),
             bfRR p0 pz' (idx9_lt 2 14 (by omega))
               (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 2 14 (by omega))))⟩⟩⟩⟩
      have hind := omInd 2 body hB env
        (fun z hz => (a9e _ _).mpr fun rs hrs hvk m4 sum hm4 hsum => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hvk' : regGetV k rs = z := by
            dsimp only [eval] at hvk; rwa [pR0] at hvk
          have hm4' : Mul E (nV 4) z m4 := (efM _ _ _ _).mp hm4
          have hsum' : Add E (regGetV dst rs) m4 sum := by
            have h1 := (efA _ _ _ _).mp hsum; rwa [pR2] at h1
          have hzeq := emU hz (zE)
          have hm4eq : m4 = z := muU hm4' (muZ (nVN 4) hz)
          have hsumeq : sum = regGetV dst rs := adU (hm4eq ▸ hsum') (adZ (r9G hdst hrs') hz)
          apply (efRR p0 pz' _ _ _).mpr
          rw [mRS _ k 12 hsrc, mRS _ dst 0 hdst, mR2]
          change RR E p0 rs pz' (regSetV k (zV) (regSetV dst sum rs))
          rw [hsumeq, rsG hdst, ← hzeq, ← hvk', rsG hsrc]
          exact hzr rs hrs' (hvk'.symm ▸ hz))
        (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hvk m4 sum hm4 hsum => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hvk' : regGetV k rs = v' := by
            dsimp only [eval] at hvk; rwa [pR0] at hvk
          have hm4' : Mul E (nV 4) v' m4 := (efM _ _ _ _).mp hm4
          have hsum' : Add E (regGetV dst rs) m4 sum := by
            have h1 := (efA _ _ _ _).mp hsum; rwa [pR2] at h1
          have hv'eq := suU hvv' (sVS v)
          have hm4eq : m4 = mV (nV 4) (sV v) :=
            (mIff (nVN 4) (sVN hv)).mp (hv'eq ▸ hm4')
          have hsumeq : sum = aV (regGetV dst rs) m4 :=
            (aIff (r9G hdst hrs') (hm4eq ▸ mVN (nVN 4) (sVN hv))).mp hsum'
          apply (efRR p0 pz' _ _ _).mpr
          rw [mRS _ k 12 hsrc, mRS _ dst 0 hdst, mR2]
          change RR E p0 rs pz' (regSetV k (zV) (regSetV dst sum rs))
          let rs1 := regSetV k v rs
          have hrs1 : R9N E rs1 := r9S hsrc hrs' hv
          have r1 := hnz rs v hrs' (hvk'.symm ▸ hvv')
          have r2 := hinc4 rs1 hrs1
          let rs2 := regSetV dst (aV (regGetV dst rs1) (nV 4)) rs1
          have hrs2 : R9N E rs2 :=
            r9S hdst hrs1 (aVN (r9G hdst hrs1) (nVN 4))
          have rg := hgo rs2 hrs2
          have hgk2 : regGetV k rs2 = v := by
            rw [rgN hsrc hdst (Ne.symm hne), rgS hsrc]
          have hgd2 : regGetV dst rs2 = aV (regGetV dst rs) (nV 4) := by
            rw [rgS hdst, rgN hdst hsrc hne]
          let m4' := mV (nV 4) v
          have hm4'N := mVN (nVN 4) hv
          have hsum2 : Add E (regGetV dst rs2) m4' sum := by
            rw [hgd2, hsumeq, hm4eq, mVs (nVN 4) hv,
              aVc hm4'N (nV 4) (nVN 4),
              ← aVa (r9G hdst hrs') (nVN 4) m4' hm4'N]
            exact aVS (aVN (r9G hdst hrs') (nVN 4)) hm4'N
          have ih' := (a9e _ _).mp ih rs2
            ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs2))
            (by dsimp only [eval]; rw [pR0]; exact hgk2)
            m4' sum ((efM _ _ _ _).mpr (mVS (nVN 4) hv))
            ((efA _ _ _ _).mpr (by rw [pR2]; exact hsum2))
          have r3 := (efRR p0 pz' _ _ _).mp ih'
          rw [mRS _ k 12 hsrc, mRS _ dst 0 hdst, mR2] at r3
          change RR E p0 rs2 pz' (regSetV k (zV) (regSetV dst sum rs2)) at r3
          have hnorm : regSetV k (zV) (regSetV dst sum rs2) =
              regSetV k (zV) (regSetV dst sum rs) := by
            dsimp only [rs2, rs1]
            rw [rsS hdst, rsC hsrc hdst (Ne.symm hne),
              rsS hsrc, rsC hdst hsrc hne]
          rw [hnorm] at r3
          exact rT (rT (rT r1 r2) rg) r3)
      refine ⟨hsrc, hlz, fun rs hrs => ?_⟩
      let m4 := mV (nV 4) (regGetV k rs)
      let sum := aV (regGetV dst rs) m4
      have ih0 := (a9e _ _).mp (hind (regGetV k rs) (r9G hsrc hrs)) rs
        ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
        (by dsimp only [eval]; rw [pR0]; rfl)
        m4 sum ((efM _ _ _ _).mpr (mVS (nVN 4) (r9G hsrc hrs)))
        ((efA _ _ _ _).mpr (by rw [pR2]; exact aVS (r9G hdst hrs) (mVN (nVN 4) (r9G hsrc hrs))))
      have r3 := (efRR p0 pz' _ _ _).mp ih0
      rw [mRS _ k 12 hsrc, mRS _ dst 0 hdst, mR2] at r3
      exact rT (hr0 rs hrs) r3
    · contradiction
  · contradiction
private theorem chkCopy3_sound_gen (hRM : InternalRegMachine E)
    {p pn : List Bool} {src : Nat} (h2 : src ≠ 2) (h8 : src ≠ 8)
    (h : chkCopy3 p src = some pn) (hl : p.length = 42) :
    src < 9 ∧ pn.length = 42 ∧
    ∀ rs, R9N E rs →
      RR E p rs pn
        (regSetV 8 (zV)
          (regSetV src (aV (regGetV 8 rs) (regGetV src rs))
            (regSetV 2 (aV (regGetV 2 rs) (regGetV src rs)) rs))) := by
  unfold chkCopy3 at h
  cases h1 : chkLin2 p src 2 8 with
  | none => simp [h1] at h
  | some p1 =>
  rw [h1] at h; dsimp only at h
  obtain ⟨hsrc, _, _, hl1, hr1⟩ := cL2S hRM (Ne.symm h2) (Ne.symm h8) (by decide) h1 hl
  obtain ⟨_, _, hln, hr2⟩ := cMS hRM h8 h hl1
  refine ⟨hsrc, hln, fun rs hrs => ?_⟩
  have r1 := hr1 rs hrs
  let rs1 := regSetV src (zV)
    (regSetV 8 (aV (regGetV 8 rs) (regGetV src rs))
      (regSetV 2 (aV (regGetV 2 rs) (regGetV src rs)) rs))
  have hrs1 : R9N E rs1 :=
    r9S hsrc (rS (rS hrs
      (aVN (rG hrs) (r9G hsrc hrs)))
      (aVN (rG hrs) (r9G hsrc hrs))) (zN)
  have r2 := hr2 rs1 hrs1
  have hnorm : regSetV 8 (zV) (regSetV src (aV (regGetV src rs1) (regGetV 8 rs1)) rs1) =
      regSetV 8 (zV)
        (regSetV src (aV (regGetV 8 rs) (regGetV src rs))
          (regSetV 2 (aV (regGetV 2 rs) (regGetV src rs)) rs)) := by
    have hgsrc : regGetV src rs1 = zV := rgS hsrc _ _
    have hg8 : regGetV 8 rs1 = aV (regGetV 8 rs) (regGetV src rs) := by
      rw [rgN (by omega) hsrc (Ne.symm h8), gS]
    rw [hgsrc, hg8, zaV _ (aVN (rG hrs) (r9G hsrc hrs))]
    dsimp only [rs1]
    rw [rsS hsrc, rsC hsrc (by omega) h8, sS,
      rsC (by omega) hsrc (Ne.symm h8), rsC hsrc (by omega) h8]
  rw [hnorm] at r2
  exact rT r1 r2
private theorem cC3S (hRM : InternalRegMachine E)
    {p pn : List Bool} {src : Nat} (h2 : src ≠ 2) (h8 : src ≠ 8)
    (h : chkCopy3 p src = some pn) (hl : p.length = 42) :
    src < 9 ∧ pn.length = 42 ∧
    ∀ rs, R9N E rs → regGetV 8 rs = zV →
      RR E p rs pn (regSetV 2 (aV (regGetV 2 rs) (regGetV src rs)) rs) := by
  obtain ⟨hsrc, hln, hgen⟩ := chkCopy3_sound_gen hRM h2 h8 h hl
  refine ⟨hsrc, hln, fun rs hrs hr8 => ?_⟩
  have r := hgen rs hrs
  have hnorm : regSetV 8 (zV)
      (regSetV src (aV (regGetV 8 rs) (regGetV src rs))
        (regSetV 2 (aV (regGetV 2 rs) (regGetV src rs)) rs)) =
      regSetV 2 (aV (regGetV 2 rs) (regGetV src rs)) rs := by
    rw [hr8, zaV _ (r9G hsrc hrs),
      rsC hsrc (by omega) h2, rsG hsrc rs,
      sC, ← hr8, rSelf rs]
  rwa [hnorm] at r
private theorem cULS (hRM : InternalRegMachine E)
    {p pz : List Bool} {src : Nat} (h5 : src ≠ 5) (h8 : src ≠ 8)
    (h : chkUnpairLoop p src = some pz) (hl : p.length = 42) :
    src < 9 ∧ pz.length = 42 ∧
    ∀ rs a b, R9N E rs → regGetV 5 rs = zV → regGetV 8 rs = zV →
      Cantor E a b (regGetV src rs) →
      RR E p rs pz (regSetV src (zV) (regSetV 5 b (regSetV 8 a rs))) := by
  unfold chkUnpairLoop at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz' =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hks
    have hk : k = src := Nat.eq_of_beq_eq_true hks; subst hk
    cases hi : chkInc pnz 5 with
    | none => simp [hi] at h
    | some p1 =>
    rw [hi] at h; dsimp only at h
    cases hs2 : resolveStep 25 p1 with
    | none => simp [hs2] at h
    | some res2 =>
    rcases res2 with ⟨p1_0, ins2⟩
    cases ins2 with
    | inc _ _ => simp [hs2] at h
    | dec k2 pnz2 pz2 =>
    rw [hs2] at h; dsimp only at h
    split at h
    · rename_i hc2
      have ⟨hk2, hpnz2⟩ := Bool.and_eq_true_iff.mp hc2
      have hk2e : k2 = 8 := Nat.eq_of_beq_eq_true hk2; subst hk2e
      cases hm : chkMove pz2 8 5 with
      | none => simp [hm] at h
      | some p3 =>
      rw [hm] at h; dsimp only at h
      split at h
      · rename_i hp3; injection h with hpz; subst hpz
        obtain ⟨hsrc, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 k pnz pz' hs hl
        obtain ⟨_, hl1, hinc5⟩ := cIS hRM hi hlnz
        obtain ⟨_, _, hlnz2, hlz2, hr2_0, hnz2, hzr2⟩ := rSD hRM 25 p1 p1_0 8 pnz2 pz2 hs2 hl1
        obtain ⟨_, _, hl3, hmov⟩ := cMS hRM (by decide) hm hlz2
        obtain ⟨_, hgo2⟩ := rGS hRM 25 pnz2 p0 hpnz2 hlnz2
        obtain ⟨_, hgo3⟩ := rGS hRM 25 p3 p0 hp3 hl3
        let body : Formula :=
          .all (.all (.all (.all (.all (.all (.all (.all (.all
            (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨k, hsrc⟩) 9)
              (.all (.all (.all (.all
                (.imp (fCantor (idx9 4 ⟨8, by omega⟩) (idx9 4 ⟨5, by omega⟩) 1)
                  (.imp (fAdd 1 13 0)
                    (.imp (fCantor 3 2 0)
                      (fRR p0 pz' (idx9 4) (setIdx k 14 (setIdx 5 2 (setIdx 8 3 (idx9 4))))))))))))))))))))))
        have hB : Bound body 2 :=
          ⟨bfR9N (idx9_lt 0 11 (by omega)),
            ⟨⟨by unfold idx9; omega, by omega⟩,
             ⟨bfC (by unfold idx9; omega) (by unfold idx9; omega) (by omega),
              ⟨bfA (by omega) (by omega) (by omega),
               ⟨bfC (by omega) (by omega) (by omega),
                bfRR p0 pz' (idx9_lt 4 15 (by omega))
                  (bound_setIdx (by omega) (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 4 15 (by omega)))))⟩⟩⟩⟩⟩
        have hind := omInd 1 body hB (fun _ => (zV : V))
          (fun z hz => (a9e _ _).mpr fun rs hrs hvk a' b' c c' hcab hadd hc' => by
            have hrs' : R9N E rs := by
              have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
            have hvk' : regGetV k rs = z := by
              dsimp only [eval] at hvk; rwa [pR0] at hvk
            have hcab' : Cantor E (regGetV 8 rs) (regGetV 5 rs) c := by
              have h1 := (efC _ _ _ _).mp hcab
              rwa [pR4, pR4] at h1
            have hadd' : Add E c z c' := (efA _ _ _ _).mp hadd
            have hc'' : Cantor E a' b' c' := (efC _ _ _ _).mp hc'
            have hceq : c' = c := adU hadd' (adZ hcab'.2.2.1 hz)
            obtain ⟨haeq, hbeq⟩ := cInj (hceq ▸ hc'') hcab'
            have hzeq := emU hz (zE)
            apply (efRR p0 pz' _ _ _).mpr
            rw [mRS _ k 14 hsrc, mRS _ 5 2 (by omega), mRS _ 8 3 (by omega), mR4]
            change RR E p0 rs pz' (regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs)))
            rw [haeq, rSelf, hbeq, rSelf,
              ← hzeq, ← hvk', rsG hsrc]
            exact hzr rs hrs' (hvk'.symm ▸ hz))
          (fun n n' hn hnn' ih => (a9e _ _).mpr fun rs hrs hvk a' b' c c' hcab hadd hc' => by
            have hrs' : R9N E rs := by
              have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
            have hvk' : regGetV k rs = n' := by
              dsimp only [eval] at hvk; rwa [pR0] at hvk
            have hcab' : Cantor E (regGetV 8 rs) (regGetV 5 rs) c := by
              have h1 := (efC _ _ _ _).mp hcab
              rwa [pR4, pR4] at h1
            have hadd' : Add E c n' c' := (efA _ _ _ _).mp hadd
            have hc'' : Cantor E a' b' c' := (efC _ _ _ _).mp hc'
            have hn'eq := suU hnn' (sVS n)
            have hadd_next : Add E (sV c) n c' := by
              have hc'eq : c' = aV c (sV n) :=
                (aIff hcab'.2.2.1 (sVN hn)).mp (hn'eq ▸ hadd')
              rw [hc'eq, aVs hcab'.2.2.1 hn, ← saV hcab'.2.2.1 n hn]
              exact aVS (sVN hcab'.2.2.1) hn
            apply (efRR p0 pz' _ _ _).mpr
            rw [mRS _ k 14 hsrc, mRS _ 5 2 (by omega), mRS _ 8 3 (by omega), mR4]
            change RR E p0 rs pz' (regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs)))
            let rs1 := regSetV k n rs
            have hrs1 : R9N E rs1 := r9S hsrc hrs' hn
            have r1 := hnz rs n hrs' (hvk'.symm ▸ hnn')
            have r2 := hinc5 rs1 hrs1
            let b1 := sV (regGetV 5 rs)
            have hb1N : NO E b1 := sVN (rG hrs')
            let rs2 := regSetV 5 (sV (regGetV 5 rs1)) rs1
            have hrs2 : R9N E rs2 := rS hrs1 (sVN (rG hrs1))
            have hgk2 : regGetV k rs2 = n := by
              rw [rgN hsrc (by omega) h5, rgS hsrc]
            have hg5_2 : regGetV 5 rs2 = b1 := by
              rw [gS, rgN (by omega) hsrc (Ne.symm h5)]
            have hg8_2 : regGetV 8 rs2 = regGetV 8 rs := by
              rw [gN, rgN (by omega) hsrc (Ne.symm h8)]
            have r2_0 := hr2_0 rs2 hrs2
            rcases nCas (regGetV 8 rs) (rG hrs') with h8z | ⟨a1, ha1N, ha1s⟩
            ·
              have h8eq := emU h8z (zE)
              have r3 := hzr2 rs2 hrs2 (hg8_2.symm ▸ h8z)
              have r4 := hmov rs2 hrs2
              let rs3 := regSetV 5 (zV) (regSetV 8 (aV (regGetV 8 rs2) (regGetV 5 rs2)) rs2)
              have hrs3 : R9N E rs3 :=
                rS (rS hrs2
                  (aVN (rG hrs2) (rG hrs2))) (zN)
              have rg := hgo3 rs3 hrs3
              have hgk3 : regGetV k rs3 = n := by
                rw [rgN hsrc (by omega) h5, rgN hsrc (by omega) h8, hgk2]
              have hg5_3 : regGetV 5 rs3 = zV := gS _ _
              have hg8_3 : regGetV 8 rs3 = b1 := by
                rw [gN, gS,
                  hg8_2, h8eq, hg5_2, zaV b1 hb1N]
              have hcab3 : Cantor E (regGetV 8 rs3) (regGetV 5 rs3) (sV c) := by
                rw [hg8_3, hg5_3]
                exact cantor_step_zero (rG hrs') (h8eq ▸ hcab')
              have ih' := (a9e _ _).mp ih rs3
                ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs3))
                (by dsimp only [eval]; rw [pR0]; exact hgk3)
                a' b' (sV c) c'
                ((efC _ _ _ _).mpr (by rw [pR4, pR4]; exact hcab3))
                ((efA _ _ _ _).mpr hadd_next)
                ((efC _ _ _ _).mpr hc'')
              have r5 := (efRR p0 pz' _ _ _).mp ih'
              rw [mRS _ k 14 hsrc, mRS _ 5 2 (by omega), mRS _ 8 3 (by omega), mR4] at r5
              change RR E p0 rs3 pz' (regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs3))) at r5
              have hnorm : regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs3)) =
                  regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs)) := by
                apply regs9_ext; intro j hj
                by_cases hjk : j = k
                · subst hjk; rw [rgS hsrc, rgS hsrc]
                · rw [rgN hj hsrc hjk, rgN hj hsrc hjk]
                  by_cases hj5 : j = 5
                  · subst hj5; rw [gS, gS]
                  · rw [rgN hj (by omega) hj5, rgN hj (by omega) hj5]
                    by_cases hj8 : j = 8
                    · subst hj8; rw [gS, gS]
                    · rw [rgN hj (by omega) hj8, rgN hj (by omega) hj8]
                      dsimp only [rs3, rs2, rs1]
                      rw [rgN hj (by omega) hj5, rgN hj (by omega) hj8,
                        rgN hj (by omega) hj5, rgN hj hsrc hjk]
              rw [hnorm] at r5
              exact rT (rT (rT (rT (rT r1 r2) r2_0) r3) r4) (rT rg r5)
            ·
              have haeq := suU ha1s (sVS a1)
              have r3 := hnz2 rs2 a1 hrs2 (hg8_2.symm ▸ ha1s)
              let rs3 := regSetV 8 a1 rs2
              have hrs3 : R9N E rs3 := rS hrs2 ha1N
              have rg := hgo2 rs3 hrs3
              have hgk3 : regGetV k rs3 = n := by
                rw [rgN hsrc (by omega) h8, hgk2]
              have hg8_3 : regGetV 8 rs3 = a1 := gS _ _
              have hg5_3 : regGetV 5 rs3 = b1 := by
                rw [gN, hg5_2]
              have hcab3 : Cantor E (regGetV 8 rs3) (regGetV 5 rs3) (sV c) := by
                rw [hg8_3, hg5_3]
                exact cantor_step_succ ha1N (rG hrs') (haeq ▸ hcab')
              have ih' := (a9e _ _).mp ih rs3
                ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs3))
                (by dsimp only [eval]; rw [pR0]; exact hgk3)
                a' b' (sV c) c'
                ((efC _ _ _ _).mpr (by rw [pR4, pR4]; exact hcab3))
                ((efA _ _ _ _).mpr hadd_next)
                ((efC _ _ _ _).mpr hc'')
              have r4 := (efRR p0 pz' _ _ _).mp ih'
              rw [mRS _ k 14 hsrc, mRS _ 5 2 (by omega), mRS _ 8 3 (by omega), mR4] at r4
              change RR E p0 rs3 pz' (regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs3))) at r4
              have hnorm : regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs3)) =
                  regSetV k (zV) (regSetV 5 b' (regSetV 8 a' rs)) := by
                apply regs9_ext; intro j hj
                by_cases hjk : j = k
                · subst hjk; rw [rgS hsrc, rgS hsrc]
                · rw [rgN hj hsrc hjk, rgN hj hsrc hjk]
                  by_cases hj5 : j = 5
                  · subst hj5; rw [gS, gS]
                  · rw [rgN hj (by omega) hj5, rgN hj (by omega) hj5]
                    by_cases hj8 : j = 8
                    · subst hj8; rw [gS, gS]
                    · rw [rgN hj (by omega) hj8, rgN hj (by omega) hj8]
                      dsimp only [rs3, rs2, rs1]
                      rw [rgN hj (by omega) hj8, rgN hj (by omega) hj5,
                        rgN hj hsrc hjk]
              rw [hnorm] at r4
              exact rT (rT (rT (rT r1 r2) r2_0) r3) (rT rg r4))
        refine ⟨hsrc, hlz, fun rs a b hrs hr5 hr8 hcab => ?_⟩
        have hadd0 : Add E (zV) (regGetV k rs) (regGetV k rs) := by
          have := aVS (zN) (r9G hsrc hrs)
          rwa [zaV _ (r9G hsrc hrs)] at this
        have ih0 := (a9e _ _).mp (hind (regGetV k rs) (r9G hsrc hrs)) rs
          ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
          (by dsimp only [eval]; rw [pR0]; rfl)
          a b (zV) (regGetV k rs)
          ((efC _ _ _ _).mpr (by rw [pR4, pR4, hr8, hr5]; exact cantor_zero_zero))
          ((efA _ _ _ _).mpr hadd0)
          ((efC _ _ _ _).mpr hcab)
        have r3 := (efRR p0 pz' _ _ _).mp ih0
        rw [mRS _ k 14 hsrc, mRS _ 5 2 (by omega), mRS _ 8 3 (by omega), mR4] at r3
        exact rT (hr0 rs hrs) r3
      · contradiction
    · contradiction
  · contradiction
private theorem cUS (hRM : InternalRegMachine E)
    {p pn : List Bool} {src dst : Nat}
    (hs5 : src ≠ 5) (hs8 : src ≠ 8) (hd8 : dst ≠ 8) (_hd5 : dst ≠ 5) (hsd : src ≠ dst)
    (h : chkUnpair p src dst = some pn) (hl : p.length = 42) :
    src < 9 ∧ dst < 9 ∧ pn.length = 42 ∧
    ∀ rs a b, R9N E rs → regGetV 5 rs = zV → regGetV 8 rs = zV →
      Cantor E a b (regGetV src rs) →
      RR E p rs pn (regSetV dst (aV (regGetV dst rs) a) (regSetV src b rs)) := by
  unfold chkUnpair at h
  cases h1 : chkUnpairLoop p src with
  | none => simp [h1] at h
  | some p1 =>
  rw [h1] at h; dsimp only at h
  cases h2 : chkMove p1 src 5 with
  | none => simp [h2] at h
  | some p2 =>
  rw [h2] at h; dsimp only at h
  obtain ⟨hsrc, hl1, hr1⟩ := cULS hRM hs5 hs8 h1 hl
  obtain ⟨_, _, hl2, hr2⟩ := cMS hRM hs5 h2 hl1
  obtain ⟨hdst, _, hln, hr3⟩ := cMS hRM hd8 h hl2
  refine ⟨hsrc, hdst, hln, fun rs a b hrs hr5 hr8 hcab => ?_⟩
  have r1 := hr1 rs a b hrs hr5 hr8 hcab
  let rs1 := regSetV src (zV) (regSetV 5 b (regSetV 8 a rs))
  have hrs1 : R9N E rs1 :=
    r9S hsrc (rS (rS hrs hcab.1) hcab.2.1) (zN)
  have r2 := hr2 rs1 hrs1
  let rs2 := regSetV 5 (zV) (regSetV src (aV (regGetV src rs1) (regGetV 5 rs1)) rs1)
  have hrs2 : R9N E rs2 :=
    rS (r9S hsrc hrs1
      (aVN (r9G hsrc hrs1) (rG hrs1))) (zN)
  have r3 := hr3 rs2 hrs2
  have hnorm : regSetV 8 (zV) (regSetV dst (aV (regGetV dst rs2) (regGetV 8 rs2)) rs2) =
      regSetV dst (aV (regGetV dst rs) a) (regSetV src b rs) := by
    have hgs1 : regGetV src rs1 = zV := rgS hsrc _ _
    have hg5_1 : regGetV 5 rs1 = b := by
      rw [rgN (by omega) hsrc (Ne.symm hs5), gS]
    have hrs2eq : rs2 = regSetV src b (regSetV 8 a rs) := by
      apply regs9_ext; intro j hj
      dsimp only [rs2]; rw [hgs1, hg5_1, zaV b hcab.2.1]; dsimp only [rs1]
      by_cases hj5 : j = 5
      · subst hj5
        rw [gS, rgN (by omega) hsrc (Ne.symm hs5),
          gN, hr5]
      · rw [rgN hj (by omega) hj5]
        by_cases hjs : j = src
        · subst hjs; rw [rgS hsrc, rgS hsrc]
        · rw [rgN hj hsrc hjs, rgN hj hsrc hjs,
            rgN hj hsrc hjs, rgN hj (by omega) hj5]
    rw [hrs2eq]
    have hgd2 : regGetV dst (regSetV src b (regSetV 8 a rs)) = regGetV dst rs := by
      rw [rgN hdst hsrc (Ne.symm hsd), rgN hdst (by omega) hd8]
    have hg8_2 : regGetV 8 (regSetV src b (regSetV 8 a rs)) = a := by
      rw [rgN (by omega) hsrc (Ne.symm hs8), gS]
    rw [hgd2, hg8_2, rsC (by omega) hdst (Ne.symm hd8),
      rsC (by omega) hsrc (Ne.symm hs8), sS,
      ← hr8, rSelf rs]
  rw [hnorm] at r3
  exact rT (rT r1 r2) r3
private theorem cPLS (hRM : InternalRegMachine E)
    {p pz : List Bool} (h : chkPairLoop p = some pz) (hl : p.length = 42) :
    pz.length = 42 ∧
    ∀ rs q, R9N E rs → regGetV 2 rs = zV →
      NO E q → mV (nV 2) q = mV (regGetV 8 rs) (sV (regGetV 8 rs)) →
      RR E p rs pz (regSetV 8 (zV) (regSetV 5 (aV (regGetV 5 rs) q) rs)) := by
  unfold chkPairLoop at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz' =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hk8
    have hk : k = 8 := Nat.eq_of_beq_eq_true hk8; subst hk
    cases hi : chkInc pnz 5 with
    | none => simp [hi] at h
    | some p1 =>
    rw [hi] at h; dsimp only at h
    cases hm : chkMove p1 2 8 with
    | none => simp [hm] at h
    | some p2 =>
    rw [hm] at h; dsimp only at h
    cases hl2c : chkLin2 p2 2 5 8 with
    | none => simp [hl2c] at h
    | some p3 =>
    rw [hl2c] at h; dsimp only at h
    split at h
    · rename_i hp3; injection h with hpz; subst hpz
      obtain ⟨_, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 8 pnz pz' hs hl
      obtain ⟨_, hl1, hinc5⟩ := cIS hRM hi hlnz
      obtain ⟨_, _, hl2, hmov⟩ := cMS hRM (by decide) hm hl1
      obtain ⟨_, _, _, hl3, hlin⟩ := cL2S hRM (by decide) (by decide) (by decide) hl2c hl2
      obtain ⟨_, hgo⟩ := rGS hRM 25 p3 p0 hp3 hl3
      let body : Formula :=
        .all (.all (.all (.all (.all (.all (.all (.all (.all
          (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨2, by omega⟩) 10) (.imp (.eq (idx9 0 ⟨8, by omega⟩) 9)
            (.all (.all (.all (.all (.imp (fSucc 13 2) (.imp (fMul 15 3 1) (.imp (fMul 13 2 1)
              (.imp (fAdd (idx9 4 ⟨5, by omega⟩) 3 0)
                (fRR p0 pz' (idx9 4) (setIdx 8 14 (setIdx 5 0 (idx9 4)))))))))))))))))))))))
      let env : Nat → V := fun i => if i = 0 then zV else nV 2
      have hB : Bound body 3 :=
        ⟨bfR9N (idx9_lt 0 12 (by omega)),
          ⟨⟨by unfold idx9; omega, by omega⟩,
           ⟨⟨by unfold idx9; omega, by omega⟩,
            ⟨bfS (by omega) (by omega),
             ⟨bfM (by omega) (by omega) (by omega),
              ⟨bfM (by omega) (by omega) (by omega),
               ⟨bfA (by unfold idx9; omega) (by omega) (by omega),
                bfRR p0 pz' (idx9_lt 4 16 (by omega))
                  (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 4 16 (by omega))))⟩⟩⟩⟩⟩⟩⟩
      have hind := omInd 2 body hB env
        (fun z hz => (a9e _ _).mpr fun rs hrs hr2 hv q v1 prod sum hv1 h2q hvp hsum => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hv' : regGetV 8 rs = z := by
            dsimp only [eval] at hv; rwa [pR0] at hv
          have hzeq := emU hz (zE)
          have h2q' : Mul E (nV 2) q prod := (efM _ _ _ _).mp h2q
          have hvp' : Mul E z v1 prod := (efM _ _ _ _).mp hvp
          have hv1' : Succ E z v1 := (efS _ _ _).mp hv1
          have hv1eq := suU hv1' (sVS z)
          have hprod0 : prod = zV := by
            have := (mIff (nZer hz) (nSuc (nZer hz) hv1')).mp hvp'
            rw [this, hzeq, hv1eq, hzeq, mVs (zN) (zN),
              mVz (zN), aVz (zN)]
          have hq0 : q = zV := tmInj h2q'.2.1 (zN)
            (((mIff (nVN 2) h2q'.2.1).mp h2q').symm.trans
              (hprod0.trans (mVz (nVN 2)).symm))
          have hsum' : Add E (regGetV 5 rs) q sum := by
            have h1 := (efA _ _ _ _).mp hsum
            rwa [pR4] at h1
          have hsumeq : sum = regGetV 5 rs := adU (hq0 ▸ hsum') (adZ (rG hrs') (zE))
          apply (efRR p0 pz' _ _ _).mpr
          rw [mRS _ 8 14 (by omega), mRS _ 5 0 (by omega), mR4]
          change RR E p0 rs pz' (regSetV 8 (zV) (regSetV 5 sum rs))
          rw [hsumeq, rSelf, ← hzeq, ← hv', rSelf]
          exact hzr rs hrs' (hv'.symm ▸ hz))
        (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hr2 hv8 q v1 prod sum hv1 h2q hvp hsum => by
          have hrs' : R9N E rs := by
            have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hr2' : regGetV 2 rs = zV := by
            dsimp only [eval] at hr2; rwa [pR0] at hr2
          have hv8' : regGetV 8 rs = v' := by
            dsimp only [eval] at hv8; rwa [pR0] at hv8
          have hv'eq : v' = sV v := suU hvv' (sVS v)
          have hv1eq : v1 = sV v' := suU ((efS _ _ _).mp hv1) (sVS v')
          have h2q' : Mul E (nV 2) q prod := (efM _ _ _ _).mp h2q
          have hvp' : Mul E v' v1 prod := (efM _ _ _ _).mp hvp
          have hsum' : Add E (regGetV 5 rs) q sum := by
            have h1 := (efA _ _ _ _).mp hsum
            rwa [pR4] at h1
          apply (efRR p0 pz' _ _ _).mpr
          rw [mRS _ 8 14 (by omega), mRS _ 5 0 (by omega), mR4]
          change RR E p0 rs pz' (regSetV 8 (zV) (regSetV 5 sum rs))
          let rs1 := regSetV 8 v rs
          have hrs1 : R9N E rs1 := rS hrs' hv
          have r1 := hnz rs v hrs' (hv8'.symm ▸ hvv')
          have r2 := hinc5 rs1 hrs1
          let rs2 := regSetV 5 (sV (regGetV 5 rs1)) rs1
          have hrs2 : R9N E rs2 := rS hrs1 (sVN (rG hrs1))
          have r3 := hmov rs2 hrs2
          let rs3 := regSetV 8 (zV) (regSetV 2 (aV (regGetV 2 rs2) (regGetV 8 rs2)) rs2)
          have hrs3 : R9N E rs3 :=
            rS (rS hrs2
              (aVN (rG hrs2) (rG hrs2))) (zN)
          have r4 := hlin rs3 hrs3
          let rs4 := regSetV 2 (zV)
            (regSetV 8 (aV (regGetV 8 rs3) (regGetV 2 rs3))
              (regSetV 5 (aV (regGetV 5 rs3) (regGetV 2 rs3)) rs3))
          have hrs4 : R9N E rs4 :=
            rS (rS (rS hrs3
              (aVN (rG hrs3) (rG hrs3)))
              (aVN (rG hrs3) (rG hrs3))) (zN)
          have rg := hgo rs4 hrs4
          have hrs4eq : rs4 = regSetV 8 v (regSetV 5 (aV (regGetV 5 rs) (sV v)) rs) := by
            have hg2_2 : regGetV 2 rs2 = zV := by
              rw [gN, gN, hr2']
            have hg8_2 : regGetV 8 rs2 = v := by
              rw [gN, gS]
            have hg5_2 : regGetV 5 rs2 = sV (regGetV 5 rs) := by
              rw [gS, gN]
            have hg8_3 : regGetV 8 rs3 = zV := gS _ _
            have hg2_3 : regGetV 2 rs3 = v := by
              rw [gN, gS,
                hg2_2, hg8_2, zaV v hv]
            have hg5_3 : regGetV 5 rs3 = sV (regGetV 5 rs) := by
              rw [gN, gN, hg5_2]
            dsimp only [rs4]; rw [hg8_3, hg2_3, hg5_3, zaV v hv,
              saV (rG hrs') v hv, ← aVs (rG hrs') hv]
            dsimp only [rs3]; rw [hg2_2, hg8_2, zaV v hv]
            dsimp only [rs2, rs1]
            apply regs9_ext; intro j hj
            match j, hj with
            | 0, _ | 1, _ | 3, _ | 4, _ | 6, _ | 7, _ => rfl
            | 2, _ => exact hr2'.symm
            | 5, _ | 8, _ => rfl
          obtain ⟨q0, hq0N, h2q0⟩ := triH v hv
          have hq_eq : q = aV q0 (sV v) := by
            apply tmInj h2q'.2.1 (aVN hq0N (sVN hv))
            rw [aVLd (nVN 2) hq0N (sV v) (sVN hv),
              h2q0, ← tri_succ_mulV hv]
            have h1 := ((mIff (nVN 2) h2q'.2.1).mp h2q').symm
            have h2 := (mIff (sVN hv) (sVN (sVN hv))).mp (hv'eq ▸ hv1eq ▸ hvp')
            exact h1.trans h2
          have hsum_next : Add E (regGetV 5 rs4) q0 sum := by
            have hg5_4 : regGetV 5 rs4 = aV (regGetV 5 rs) (sV v) := by
              rw [hrs4eq, gN, gS]
            have hsumeq : sum = aV (regGetV 5 rs) q :=
              (aIff (rG hrs') h2q'.2.1).mp hsum'
            rw [hg5_4, hsumeq, hq_eq, aVc hq0N (sV v) (sVN hv),
              ← aVa (rG hrs') (sVN hv) q0 hq0N]
            exact aVS (aVN (rG hrs') (sVN hv)) hq0N
          have ih' := (a9e _ _).mp ih rs4
            ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs4))
            (by dsimp only [eval]; rw [pR0, hrs4eq,
                  gN, gN, hr2']; rfl)
            (by dsimp only [eval]; rw [pR0, hrs4eq, gS]; rfl)
            q0 (sV v) (mV v (sV v)) sum
            ((efS _ _ _).mpr (sVS v))
            ((efM _ _ _ _).mpr (h2q0 ▸ mVS (nVN 2) hq0N))
            ((efM _ _ _ _).mpr (mVS hv (sVN hv)))
            ((efA _ _ _ _).mpr (by rw [pR4]; exact hsum_next))
          have r5 := (efRR p0 pz' _ _ _).mp ih'
          rw [mRS _ 8 14 (by omega), mRS _ 5 0 (by omega), mR4] at r5
          change RR E p0 rs4 pz' (regSetV 8 (zV) (regSetV 5 sum rs4)) at r5
          have hnorm : regSetV 8 (zV) (regSetV 5 sum rs4) =
              regSetV 8 (zV) (regSetV 5 sum rs) := by
            rw [hrs4eq]; rcases rs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; rfl
          rw [hnorm] at r5
          exact rT (rT (rT (rT (rT r1 r2) r3) r4) rg) r5)
      refine And.intro hlz (fun rs q hrs hr2 hqN h2q => ?_)
      let v := regGetV 8 rs
      have hvN := rG hrs
      let sum := aV (regGetV 5 rs) q
      have ih0 := (a9e _ _).mp (hind v hvN) rs
        ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
        (by dsimp only [eval]; rw [pR0]; exact hr2)
        (by dsimp only [eval]; rw [pR0]; rfl)
        q (sV v) (mV v (sV v)) sum
        ((efS _ _ _).mpr (sVS v))
        ((efM _ _ _ _).mpr (h2q ▸ mVS (nVN 2) hqN))
        ((efM _ _ _ _).mpr (mVS hvN (sVN hvN)))
        ((efA _ _ _ _).mpr (by rw [pR4]; exact aVS (rG hrs) hqN))
      have r3 := (efRR p0 pz' _ _ _).mp ih0
      rw [mRS _ 8 14 (by omega), mRS _ 5 0 (by omega), mR4] at r3
      exact rT (hr0 rs hrs) r3
    · contradiction
  · contradiction
private theorem cP3S (hRM : InternalRegMachine E)
    {p pn : List Bool} (h : chkPushR3 p = some pn) (hl : p.length = 42) :
    pn.length = 42 ∧
    ∀ r0 r1 r2 r3 r4 r6 r7 c,
      NO E r0 → NO E r1 → NO E r2 → NO E r3 →
      NO E r4 → NO E r6 → NO E r7 → Cantor E r2 r0 c →
      RR E p ⟨r0, r1, r2, r3, r4, zV, r6, r7, zV⟩
        pn ⟨c, r1, zV, r3, r4, zV, r6, r7, zV⟩ := by
  unfold chkPushR3 at h
  cases h1 : chkMove p 8 2 with
  | none => simp [h1] at h
  | some p1 =>
  rw [h1] at h; dsimp only at h
  cases h2 : chkMove p1 2 0 with
  | none => simp [h2] at h
  | some p2 =>
  rw [h2] at h; dsimp only at h
  cases h3 : chkLin2 p2 2 5 8 with
  | none => simp [h3] at h
  | some p3 =>
  rw [h3] at h; dsimp only at h
  cases h4 : chkPairLoop p3 with
  | none => simp [h4] at h
  | some p4 =>
  rw [h4] at h; dsimp only at h
  obtain ⟨_, _, hl1, hr1⟩ := cMS hRM (by decide) h1 hl
  obtain ⟨_, _, hl2, hr2⟩ := cMS hRM (by decide) h2 hl1
  obtain ⟨_, _, _, hl3, hr3⟩ := cL2S hRM (by decide) (by decide) (by decide) h3 hl2
  obtain ⟨hl4, hr4⟩ := cPLS hRM h4 hl3
  obtain ⟨_, _, hln, hr5⟩ := cMS hRM (by decide) h hl4
  refine ⟨hln, fun r0 r1 r2 r3 r4 r6 r7 c h0N h1N h2N h3N h4N h6N h7N hcant => ?_⟩
  have hzN : NO E zV := zN
  let s := aV r2 r0
  have hsN := aVN h2N h0N
  obtain ⟨q, hqN, h2q⟩ := triH s hsN
  have hc_eq : c = aV r0 q := by
    apply tmInj hcant.2.2.1 (aVN h0N hqN)
    rw [cEqF hcant, aVLd (nVN 2) h0N q hqN,
      h2q, aVc (mVN (nVN 2) h0N) _ (mVN hsN (sVN hsN))]
  have s1 := hr1 ⟨r0, r1, r2, r3, r4, zV, r6, r7, zV⟩ ⟨h0N, h1N, h2N, h3N, h4N, hzN, h6N, h7N, hzN⟩
  have s2 := hr2 ⟨r0, r1, zV, r3, r4, zV, r6, r7, r2⟩ ⟨h0N, h1N, hzN, h3N, h4N, hzN, h6N, h7N, h2N⟩
  have s3 := hr3 ⟨zV, r1, r0, r3, r4, zV, r6, r7, r2⟩ ⟨hzN, h1N, h0N, h3N, h4N, hzN, h6N, h7N, h2N⟩
  have s4 := hr4 ⟨zV, r1, zV, r3, r4, r0, r6, r7, s⟩ q ⟨hzN, h1N, hzN, h3N, h4N, h0N, h6N, h7N, hsN⟩ rfl hqN h2q
  have s5 := hr5 ⟨zV, r1, zV, r3, r4, c, r6, r7, zV⟩ ⟨hzN, h1N, hzN, h3N, h4N, hcant.2.2.1, h6N, h7N, hzN⟩
  simp only [regGetV, regSetV] at s1 s2 s3 s4 s5
  rw [zaV r2 h2N] at s1
  rw [zaV r0 h0N] at s2
  rw [zaV r0 h0N] at s3
  rw [← hc_eq] at s4
  rw [zaV c hcant.2.2.1] at s5
  exact rT (rT (rT (rT s1 s2) s3) s4) s5
private theorem cPP4S (hRM : InternalRegMachine E)
    {p pn : List Bool} (h : chkPopPair4 p = some pn) (hl : p.length = 42) :
    pn.length = 42 ∧
    ∀ a s r1 r2 r3 r4 r6 r7 stk ic,
      NO E a → NO E s → NO E r1 → NO E r2 →
      NO E r3 → NO E r4 → NO E r6 → NO E r7 →
      Cantor E a s stk → CalcIc E a r2 ic →
      RR E p ⟨stk, r1, r2, r3, r4, zV, r6, r7, zV⟩
        pn ⟨s, r1, ic, r3, r4, zV, r6, r7, zV⟩ := by
  unfold chkPopPair4 at h
  cases h1 : chkUnpairLoop p 0 with
  | none => simp [h1] at h
  | some p1 =>
  rw [h1] at h; dsimp only at h
  cases h2 : chkMove p1 0 5 with
  | none => simp [h2] at h
  | some p2 =>
  rw [h2] at h; dsimp only at h
  cases h3 : chkLin2 p2 2 5 8 with
  | none => simp [h3] at h
  | some p3 =>
  rw [h3] at h; dsimp only at h
  cases h4 : chkPairLoop p3 with
  | none => simp [h4] at h
  | some p4 =>
  rw [h4] at h; dsimp only at h
  obtain ⟨_, hl1, hr1⟩ := cULS hRM (by decide) (by decide) h1 hl
  obtain ⟨_, _, hl2, hr2⟩ := cMS hRM (by decide) h2 hl1
  obtain ⟨_, _, _, hl3, hr3⟩ := cL2S hRM (by decide) (by decide) (by decide) h3 hl2
  obtain ⟨hl4, hr4⟩ := cPLS hRM h4 hl3
  obtain ⟨_, hln, hr5⟩ := cL4S hRM (by decide) (by decide) h hl4
  refine ⟨hln, fun a s r1 r2 r3 r4 r6 r7 stk ic haN hsN h1N h2N h3N h4N h6N h7N hstk hic => ?_⟩
  have hzN : NO E zV := zN
  rcases hic with ⟨cp, four, hcp, h4num, h4mul⟩
  have h4eq := nmU h4num (nVnm 4); subst h4eq
  have hiceq : ic = mV (nV 4) cp := (mIff (nVN 4) hcp.2.2.1).mp h4mul
  let sum := aV a r2
  have hsumN := aVN haN h2N
  obtain ⟨q, hqN, h2q⟩ := triH sum hsumN
  have hcp_eq : cp = aV r2 q := by
    apply tmInj hcp.2.2.1 (aVN h2N hqN)
    rw [cEqF hcp, aVLd (nVN 2) h2N q hqN,
      h2q, aVc (mVN (nVN 2) h2N) _ (mVN hsumN (sVN hsumN))]
  have s1 := hr1 ⟨stk, r1, r2, r3, r4, zV, r6, r7, zV⟩ a s ⟨hstk.2.2.1, h1N, h2N, h3N, h4N, hzN, h6N, h7N, hzN⟩ rfl rfl hstk
  have s2 := hr2 ⟨zV, r1, r2, r3, r4, s, r6, r7, a⟩ ⟨hzN, h1N, h2N, h3N, h4N, hsN, h6N, h7N, haN⟩
  have s3 := hr3 ⟨s, r1, r2, r3, r4, zV, r6, r7, a⟩ ⟨hsN, h1N, h2N, h3N, h4N, hzN, h6N, h7N, haN⟩
  have s4 := hr4 ⟨s, r1, zV, r3, r4, r2, r6, r7, sum⟩ q ⟨hsN, h1N, hzN, h3N, h4N, h2N, h6N, h7N, hsumN⟩ rfl hqN h2q
  have s5 := hr5 ⟨s, r1, zV, r3, r4, cp, r6, r7, zV⟩ ⟨hsN, h1N, hzN, h3N, h4N, hcp.2.2.1, h6N, h7N, hzN⟩
  simp only [regGetV, regSetV] at s1 s2 s3 s4 s5
  rw [zaV s hsN] at s2
  rw [zaV r2 h2N] at s3
  rw [← hcp_eq] at s4
  rw [zaV _ (mVN (nVN 4) hcp.2.2.1), ← hiceq] at s5
  exact rT (rT (rT (rT s1 s2) s3) s4) s5
private def chkNeqClean (q : List Bool) : Option (List Bool) :=
  match chkZero q 7 with
  | some q1 =>
    match resolveStep 25 q1 with
    | some (q1_0, .dec k pnz pz) =>
      if Nat.beq k 8 then
        match chkZero pnz 7 with
        | some q2 => if reachesGoto 25 q2 q1_0 then some pz else none
        | none => none
      else none
    | _ => none
  | none => none
private theorem cNCS (hRM : InternalRegMachine E)
    {q pn : List Bool} (h : chkNeqClean q = some pn) (hl : q.length = 42) :
    pn.length = 42 ∧
    ∀ rs, R9N E rs → RR E q rs pn (regSetV 8 (zV) (regSetV 7 (zV) rs)) := by
  unfold chkNeqClean at h
  cases hz1 : chkZero q 7 with
  | none => simp [hz1] at h
  | some q1 =>
  rw [hz1] at h; dsimp only at h
  cases hs : resolveStep 25 q1 with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨q1_0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hk8
    have hk : k = 8 := Nat.eq_of_beq_eq_true hk8; subst hk
    cases hz2 : chkZero pnz 7 with
    | none => simp [hz2] at h
    | some q2 =>
    rw [hz2] at h; dsimp only at h
    split at h
    · rename_i hq2; injection h with hpn; subst hpn
      obtain ⟨_, hl1, hzero1⟩ := cZS hRM hz1 hl
      obtain ⟨_, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 q1 q1_0 8 pnz pz hs hl1
      obtain ⟨_, hl2, hzero2⟩ := cZS hRM hz2 hlnz
      obtain ⟨_, hgo⟩ := rGS hRM 25 q2 q1_0 hq2 hl2
      let body : Formula :=
        .all (.all (.all (.all (.all (.all (.all (.all (.all
          (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨7, by omega⟩) 10) (.imp (.eq (idx9 0 ⟨8, by omega⟩) 9)
            (fRR q1_0 pz (idx9 0) (setIdx 8 10 (idx9 0))))))))))))))
      have hB : Bound body 2 :=
        ⟨bfR9N (idx9_lt 0 11 (by omega)),
          ⟨⟨by unfold idx9; omega, by omega⟩,
           ⟨⟨by unfold idx9; omega, by omega⟩,
            bfRR q1_0 pz (idx9_lt 0 11 (by omega)) (bound_setIdx (by omega) (idx9_lt 0 11 (by omega)))⟩⟩⟩
      have hind := omInd 1 body hB (fun _ => (zV : V))
        (fun z hz => (a9e _ _).mpr fun rs hrs _ hv8 => by
          have hrs' : R9N E rs := by have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hv8' : regGetV 8 rs = z := by
            dsimp only [eval] at hv8; rwa [pR0] at hv8
          have hzeq := emU hz (zE)
          apply (efRR q1_0 pz _ _ _).mpr
          rw [mRS _ 8 10 (by omega), mR0]
          change RR E q1_0 rs pz (regSetV 8 (zV) rs)
          rw [← hzeq, ← hv8', rSelf]
          exact hzr rs hrs' (hv8'.symm ▸ hz))
        (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hr7 hv8 => by
          have hrs' : R9N E rs := by have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
          have hr7' : regGetV 7 rs = zV := by
            dsimp only [eval] at hr7; rwa [pR0] at hr7
          have hv8' : regGetV 8 rs = v' := by
            dsimp only [eval] at hv8; rwa [pR0] at hv8
          apply (efRR q1_0 pz _ _ _).mpr
          rw [mRS _ 8 10 (by omega), mR0]
          change RR E q1_0 rs pz (regSetV 8 (zV) rs)
          let rs1 := regSetV 8 v rs
          have hrs1 : R9N E rs1 := rS hrs' hv
          have r2 := hnz rs v hrs' (hv8'.symm ▸ hvv')
          have r3 := hzero2 rs1 hrs1
          have h7_1 : regGetV 7 rs1 = zV := by
            rw [gN, hr7']
          have hrs1eq : regSetV 7 (zV) rs1 = rs1 := by rw [← h7_1, rSelf]
          rw [hrs1eq] at r3
          have rg := hgo rs1 hrs1
          have ih' := (a9e _ _).mp ih rs1
            ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs1))
            (by dsimp only [eval]; rw [pR0]; exact h7_1)
            (by dsimp only [eval]; rw [pR0]; exact gS v rs)
          have r4 := (efRR q1_0 pz _ _ _).mp ih'
          rw [mRS _ 8 10 (by omega), mR0] at r4
          change RR E q1_0 rs1 pz (regSetV 8 (zV) rs1) at r4
          rw [sS] at r4
          exact rT (rT (rT r2 r3) rg) r4)
      refine ⟨hlz, fun rs hrs => ?_⟩
      have r1 := hzero1 rs hrs
      let rs0 := regSetV 7 (zV) rs
      have hrs0 : R9N E rs0 := rS hrs (zN)
      have r0 := hr0 rs0 hrs0
      have ih0 := (a9e _ _).mp (hind (regGetV 8 rs0) (rG hrs0)) rs0
        ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs0))
        (by dsimp only [eval]; rw [pR0]; exact gS _ _)
        (by dsimp only [eval]; rw [pR0]; rfl)
      have r2 := (efRR q1_0 pz _ _ _).mp ih0
      rw [mRS _ 8 10 (by omega), mR0] at r2
      exact rT (rT r1 r0) r2
    · contradiction
  · contradiction
private def chkEq89 (p : List Bool) : Option (List Bool × List Bool) :=
  match resolveStep 25 p with
  | some (p0, .dec k pnz pz) =>
    if Nat.beq k 7 then
      match resolveStep 25 pnz with
      | some (_, .dec k1 pnz1 pz1) =>
        if Nat.beq k1 8 && reachesGoto 25 pnz1 p0 then
          match chkNeqClean pz1 with
          | some neq1 =>
            let neq1' := resolveGoto 25 neq1
            match resolveStep 25 pz with
            | some (_, .dec k2 pnz2 pz2) =>
              if Nat.beq k2 8 then
                match chkNeqClean pnz2 with
                | some neq2 => if reachesGoto 25 neq2 neq1' then some (pz2, neq1') else none
                | none => none
              else none
            | _ => none
          | none => none
        else none
      | _ => none
    else none
  | _ => none
private theorem cES (hRM : InternalRegMachine E)
    {p peq pneq : List Bool} (h : chkEq89 p = some (peq, pneq)) (hl : p.length = 42) :
    peq.length = 42 ∧ pneq.length = 42 ∧
    (∀ rs, R9N E rs → regGetV 7 rs = regGetV 8 rs →
      RR E p rs peq (regSetV 8 (zV) (regSetV 7 (zV) rs))) ∧
    (∀ rs, R9N E rs → regGetV 7 rs ≠ regGetV 8 rs →
      RR E p rs pneq (regSetV 8 (zV) (regSetV 7 (zV) rs))) := by
  unfold chkEq89 at h
  cases hs : resolveStep 25 p with
  | none => simp [hs] at h
  | some res =>
  rcases res with ⟨p0, ins⟩
  cases ins with
  | inc _ _ => simp [hs] at h
  | dec k pnz pz =>
  rw [hs] at h; dsimp only at h
  split at h
  · rename_i hk7; have hk : k = 7 := Nat.eq_of_beq_eq_true hk7; subst hk
    cases hs1 : resolveStep 25 pnz with
    | none => simp [hs1] at h
    | some res1 =>
    rcases res1 with ⟨p1_0, ins1⟩
    cases ins1 with
    | inc _ _ => simp [hs1] at h
    | dec k1 pnz1 pz1 =>
    rw [hs1] at h; dsimp only at h
    split at h
    · rename_i hc1
      have ⟨hk1, hpnz1⟩ := Bool.and_eq_true_iff.mp hc1
      have hk1e : k1 = 8 := Nat.eq_of_beq_eq_true hk1; subst hk1e
      cases hnc1 : chkNeqClean pz1 with
      | none => simp [hnc1] at h
      | some neq1 =>
      rw [hnc1] at h; dsimp only at h
      cases hs2 : resolveStep 25 pz with
      | none => simp [hs2] at h
      | some res2 =>
      rcases res2 with ⟨p2_0, ins2⟩
      cases ins2 with
      | inc _ _ => simp [hs2] at h
      | dec k2 pnz2 pz2 =>
      rw [hs2] at h; dsimp only at h
      split at h
      · rename_i hk2; have hk2e : k2 = 8 := Nat.eq_of_beq_eq_true hk2; subst hk2e
        cases hnc2 : chkNeqClean pnz2 with
        | none => simp [hnc2] at h
        | some neq2 =>
        rw [hnc2] at h; dsimp only at h
        split at h
        · rename_i hneq; injection h with hpair
          have hpeq : peq = pz2 ∧ pneq = resolveGoto 25 neq1 := by cases hpair; exact ⟨rfl, rfl⟩
          rcases hpeq with ⟨rfl, rfl⟩
          obtain ⟨_, _, hlnz, hlz, hr0, hnz, hzr⟩ := rSD hRM 25 p p0 7 pnz pz hs hl
          obtain ⟨_, _, hlnz1, hlz1, hr1_0, hnz1, hzr1⟩ := rSD hRM 25 pnz p1_0 8 pnz1 pz1 hs1 hlnz
          obtain ⟨hlneq1, hcl1⟩ := cNCS hRM hnc1 hlz1
          obtain ⟨hlneq, hrg1⟩ := rGoS hRM 25 neq1 hlneq1
          obtain ⟨_, _, hlnz2, hleq, hr2_0, hnz2, hzr2⟩ := rSD hRM 25 pz p2_0 8 pnz2 peq hs2 hlz
          obtain ⟨hlneq2, hcl2⟩ := cNCS hRM hnc2 hlnz2
          obtain ⟨_, hgo1⟩ := rGS hRM 25 pnz1 p0 hpnz1 hlnz1
          obtain ⟨_, hgo2⟩ := rGS hRM 25 neq2 (resolveGoto 25 neq1) hneq hlneq2
          let body : Formula :=
            .all (.all (.all (.all (.all (.all (.all (.all (.all
              (.imp (fR9N (idx9 0)) (.imp (.eq (idx9 0 ⟨7, by omega⟩) 9)
                (.and
                  (.imp (.eq (idx9 0 ⟨7, by omega⟩) (idx9 0 ⟨8, by omega⟩))
                    (fRR p0 peq (idx9 0) (setIdx 8 10 (setIdx 7 10 (idx9 0)))))
                  (.imp (fNot (.eq (idx9 0 ⟨7, by omega⟩) (idx9 0 ⟨8, by omega⟩)))
                    (fRR p0 (resolveGoto 25 neq1) (idx9 0) (setIdx 8 10 (setIdx 7 10 (idx9 0))))))))))))))))
          have hB : Bound body 2 :=
            ⟨bfR9N (idx9_lt 0 11 (by omega)),
              ⟨⟨by unfold idx9; omega, by omega⟩,
               ⟨⟨⟨by unfold idx9; omega, by unfold idx9; omega⟩,
                 bfRR p0 peq (idx9_lt 0 11 (by omega))
                   (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 0 11 (by omega))))⟩,
                ⟨bound_fNot ⟨by unfold idx9; omega, by unfold idx9; omega⟩,
                 bfRR p0 (resolveGoto 25 neq1) (idx9_lt 0 11 (by omega))
                   (bound_setIdx (by omega) (bound_setIdx (by omega) (idx9_lt 0 11 (by omega))))⟩⟩⟩⟩
          have hind := omInd 1 body hB (fun _ => (zV : V))
            (fun z hz => (a9e _ _).mpr fun rs hrs hv7 => by
              have hrs' : R9N E rs := by have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
              have hv7' : regGetV 7 rs = z := by
                dsimp only [eval] at hv7; rwa [pR0] at hv7
              have hzeq := emU hz (zE)
              constructor
              · intro heq
                have heq' : regGetV 7 rs = regGetV 8 rs := by
                  dsimp only [eval] at heq; rwa [pR0, pR0] at heq
                apply (efRR p0 peq _ _ _).mpr
                rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0]
                change RR E p0 rs peq (regSetV 8 (zV) (regSetV 7 (zV) rs))
                rw [← hzeq, ← hv7', rSelf, heq', rSelf]
                exact rT (hzr rs hrs' (hv7'.symm ▸ hz))
                  (rT (hr2_0 rs hrs') (hzr2 rs hrs' (by rw [← heq', hv7']; exact hz)))
              · intro hne
                have hne' : regGetV 7 rs ≠ regGetV 8 rs := by
                  dsimp only [fNot, eval] at hne; rwa [pR0, pR0] at hne
                apply (efRR p0 (resolveGoto 25 neq1) _ _ _).mpr
                rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0]
                change RR E p0 rs (resolveGoto 25 neq1) (regSetV 8 (zV) (regSetV 7 (zV) rs))
                rcases nCas (regGetV 8 rs) (rG hrs') with h8z | ⟨w', hw'N, hw's⟩
                · exact False.elim (hne' (hv7'.trans (emU hz h8z)))
                · have r1 := hzr rs hrs' (hv7'.symm ▸ hz)
                  have r2 := rT (hr2_0 rs hrs') (hnz2 rs w' hrs' hw's)
                  let rs1 := regSetV 8 w' rs
                  have hrs1 : R9N E rs1 := rS hrs' hw'N
                  have r3 := hcl2 rs1 hrs1
                  have hnorm : regSetV 8 (zV) (regSetV 7 (zV) rs1) =
                      regSetV 8 (zV) (regSetV 7 (zV) rs) := by
                    dsimp only [rs1]
                    rw [sC, sS,
                      sC]
                  rw [hnorm] at r3
                  have rg := hgo2 (regSetV 8 (zV) (regSetV 7 (zV) rs))
                    (rS (rS hrs' (zN)) (zN))
                  exact rT (rT (rT r1 r2) r3) rg)
            (fun v v' hv hvv' ih => (a9e _ _).mpr fun rs hrs hv7 => by
              have hrs' : R9N E rs := by have := (efR9N (idx9 0) _).mp hrs; rwa [mR0] at this
              have hv7' : regGetV 7 rs = v' := by
                dsimp only [eval] at hv7; rwa [pR0] at hv7
              let rs1 := regSetV 7 v rs
              have hrs1 : R9N E rs1 := rS hrs' hv
              have r1 := hnz rs v hrs' (hv7'.symm ▸ hvv')
              have hg8_1 : regGetV 8 rs1 = regGetV 8 rs := gN _ _
              rcases nCas (regGetV 8 rs) (rG hrs') with h8z | ⟨w', hw'N, hw's⟩
              · constructor
                · intro heq
                  have heq' : regGetV 7 rs = regGetV 8 rs := by
                    dsimp only [eval] at heq; rwa [pR0, pR0] at heq
                  rw [← heq', hv7'] at h8z
                  exact False.elim (h8z v ((hvv' v).mpr (Or.inr rfl)))
                · intro _
                  apply (efRR p0 (resolveGoto 25 neq1) _ _ _).mpr
                  rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0]
                  change RR E p0 rs (resolveGoto 25 neq1) (regSetV 8 (zV) (regSetV 7 (zV) rs))
                  have r2 := rT (hr1_0 rs1 hrs1) (hzr1 rs1 hrs1 (by rw [hg8_1]; exact h8z))
                  have r3 := hcl1 rs1 hrs1
                  dsimp only [rs1] at r3; rw [sS] at r3
                  have rg := hrg1 (regSetV 8 (zV) (regSetV 7 (zV) rs))
                    (rS (rS hrs' (zN)) (zN))
                  exact rT (rT (rT r1 r2) r3) rg
              · have r2 := rT (hr1_0 rs1 hrs1) (hnz1 rs1 w' hrs1 (by rw [hg8_1]; exact hw's))
                let rs2 := regSetV 8 w' rs1
                have hrs2 : R9N E rs2 := rS hrs1 hw'N
                have rg := hgo1 rs2 hrs2
                have hg7_2 : regGetV 7 rs2 = v := by
                  rw [gN, gS]
                have hg8_2 : regGetV 8 rs2 = w' := gS _ _
                have hnorm : regSetV 8 (zV) (regSetV 7 (zV) rs2) =
                    regSetV 8 (zV) (regSetV 7 (zV) rs) := by
                  dsimp only [rs2, rs1]
                  rcases rs with ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩; rfl
                have ih' := (a9e _ _).mp ih rs2
                  ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs2))
                  (by dsimp only [eval]; rw [pR0]; exact hg7_2)
                have hvw_iff : v' = regGetV 8 rs ↔ v = w' := by
                  constructor
                  · intro hveq
                    have hsub : Succ E w' v' := hveq ▸ hw's
                    rcases nTri v hv w' hw'N with hlt | rfl | hgt
                    · have hlt2 := (hvv' w').mp ((hsub w').mpr (Or.inr rfl))
                      rcases hlt2 with hwv | hwv
                      · exact False.elim (mem_asymm hlt hwv)
                      · exact False.elim (mem_irrefl v (hwv ▸ hlt))
                    · rfl
                    · have hlt2 := (hsub v).mp ((hvv' v).mpr (Or.inr rfl))
                      rcases hlt2 with hvw | hvw
                      · exact False.elim (mem_asymm hgt hvw)
                      · exact False.elim (mem_irrefl w' (hvw ▸ hgt))
                  · intro hvw; subst hvw; exact suU hvv' hw's
                constructor
                · intro heq
                  have heq' : regGetV 7 rs = regGetV 8 rs := by
                    dsimp only [eval] at heq; rwa [pR0, pR0] at heq
                  have hvw : v = w' := hvw_iff.mp (hv7'.symm.trans heq')
                  have r3 := (efRR p0 peq _ _ _).mp (ih'.1 (by
                    dsimp only [eval]; rw [pR0, pR0, hg7_2, hg8_2]; exact hvw))
                  rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0] at r3
                  change RR E p0 rs2 peq (regSetV 8 (zV) (regSetV 7 (zV) rs2)) at r3
                  rw [hnorm] at r3
                  apply (efRR p0 peq _ _ _).mpr
                  rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0]
                  exact rT (rT (rT r1 r2) rg) r3
                · intro hne
                  have hne' : regGetV 7 rs ≠ regGetV 8 rs := by
                    dsimp only [fNot, eval] at hne; rwa [pR0, pR0] at hne
                  have hvw : v ≠ w' := fun h => hne' (hv7'.trans (hvw_iff.mpr h))
                  have r3 := (efRR p0 (resolveGoto 25 neq1) _ _ _).mp (ih'.2 (by
                    dsimp only [fNot, eval]; rw [pR0, pR0, hg7_2, hg8_2]; exact hvw))
                  rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0] at r3
                  change RR E p0 rs2 (resolveGoto 25 neq1) (regSetV 8 (zV) (regSetV 7 (zV) rs2)) at r3
                  rw [hnorm] at r3
                  apply (efRR p0 (resolveGoto 25 neq1) _ _ _).mpr
                  rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0]
                  exact rT (rT (rT r1 r2) rg) r3)
          refine ⟨hleq, hlneq, fun rs hrs heq => ?_, fun rs hrs hne => ?_⟩
          · have ih0 := (a9e _ _).mp (hind (regGetV 7 rs) (rG hrs)) rs
              ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
              (by dsimp only [eval]; rw [pR0]; rfl)
            have r2 := (efRR p0 peq _ _ _).mp (ih0.1 (by
              dsimp only [eval]; rw [pR0, pR0]; exact heq))
            rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0] at r2
            exact rT (hr0 rs hrs) r2
          · have ih0 := (a9e _ _).mp (hind (regGetV 7 rs) (rG hrs)) rs
              ((efR9N (idx9 0) _).mpr (by rw [mR0]; exact hrs))
              (by dsimp only [eval]; rw [pR0]; rfl)
            have r2 := (efRR p0 (resolveGoto 25 neq1) _ _ _).mp (ih0.2 (by
              dsimp only [fNot, eval]; rw [pR0, pR0]; exact hne))
            rw [mRS _ 8 10 (by omega), mRS _ 7 10 (by omega), mR0] at r2
            exact rT (hr0 rs hrs) r2
        · contradiction
      · contradiction
    · contradiction
  · contradiction
open Classical in
private noncomputable def cV (a b : V) : V :=
  if h : NO E a ∧ NO E b then Classical.choose (cEx h.1 h.2) else zV
private theorem cVS {a b : V} (ha : NO E a) (hb : NO E b) :
    Cantor E a b (cV a b) := by
  classical
  unfold cV; rw [dif_pos ⟨ha, hb⟩]; exact Classical.choose_spec (cEx ha hb)
private theorem cVN {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (cV a b) := (cVS ha hb).2.2.1
private theorem cVEq {a b c : V} (h : Cantor E a b c) :
    cV a b = c :=
  cUnq (cVS h.1 h.2.1) h
private noncomputable def icV (a b : V) : V :=
  mV (nV 4) (cV a b)
private theorem icV_spec {a b : V} (ha : NO E a) (hb : NO E b) :
    CalcIc E a b (icV a b) :=
  ⟨cV a b, nV 4, cVS ha hb, nVnm 4,
   mVS (nVN 4) (cVN ha hb)⟩
private theorem icV_nat {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (icV a b) :=
  mVN (nVN 4) (cVN ha hb)
private theorem icV_eq {a b r : V} (h : CalcIc E a b r) :
    icV a b = r := by
  rcases h with ⟨p, f, hcp, hf, hm⟩
  have hfeq := nmU hf (nVnm 4); subst hfeq
  have hpeq := cVEq hcp
  exact muU (hpeq ▸ mVS (nVN 4) (cVN hcp.1 hcp.2.1)) hm
private noncomputable def mcV (a b : V) : V :=
  sV (icV a b)
private theorem mcV_nat {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (mcV a b) := sVN (icV_nat ha hb)
private theorem mcV_eq {a b r : V} (h : CalcMc E a b r) :
    mcV a b = r := by
  rcases h with ⟨ic, hic, hs⟩
  have := icV_eq hic
  exact suU (this ▸ sVS _) hs
private noncomputable def ucV (a b : V) : V :=
  aV (icV b a) (nV 2)
private theorem ucV_nat {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (ucV a b) := aVN (icV_nat hb ha) (nVN 2)
private theorem ucV_eq {a b r : V} (h : CalcUc E a b r) :
    ucV a b = r := by
  rcases h with ⟨p, f, q, t, hcp, hf, hm, ht, ha⟩
  have hfeq := nmU hf (nVnm 4); subst hfeq
  have hteq := nmU ht (nVnm 2); subst hteq
  have hpeq := cVEq hcp
  have hqeq : icV b a = q :=
    muU (hpeq ▸ mVS (nVN 4) (cVN hcp.1 hcp.2.1)) hm
  exact adU (hqeq ▸ aVS (icV_nat hcp.1 hcp.2.1) (nVN 2)) ha
private noncomputable def ecV (a b : V) : V :=
  aV (icV a b) (nV 3)
private theorem ecV_nat {a b : V} (ha : NO E a) (hb : NO E b) :
    NO E (ecV a b) := aVN (icV_nat ha hb) (nVN 3)
private theorem ecV_eq {a b r : V} (h : CalcEc E a b r) :
    ecV a b = r := by
  rcases h with ⟨p, f, q, t, hcp, hf, hm, ht, ha⟩
  have hfeq := nmU hf (nVnm 4); subst hfeq
  have hteq := nmU ht (nVnm 3); subst hteq
  have hpeq := cVEq hcp
  have hqeq : icV a b = q :=
    muU (hpeq ▸ mVS (nVN 4) (cVN hcp.1 hcp.2.1)) hm
  exact adU (hqeq ▸ aVS (icV_nat hcp.1 hcp.2.1) (nVN 3)) ha
private theorem ncV_eq {b r : V} (h : CalcNc E b r) :
    icV b (nV 1) = r := by
  rcases h with ⟨one, h1, hic⟩
  have h1eq := nmU h1 (nVnm 1); subst h1eq
  exact icV_eq hic
private inductive Sym where
  | vF0 | vG0 | vU0 | vX | vY | vZ
  | zero | one
  | ic (a b : Sym) | mc (a b : Sym) | uc (a b : Sym) | ec (a b : Sym)
  deriving BEq
private noncomputable def Sym.evalV (f0 g0 u0 x y z : V) : Sym → V
  | .vF0 => f0 | .vG0 => g0 | .vU0 => u0 | .vX => x | .vY => y | .vZ => z
  | .zero => zV | .one => nV 1
  | .ic a b => icV (a.evalV f0 g0 u0 x y z) (b.evalV f0 g0 u0 x y z)
  | .mc a b => mcV (a.evalV f0 g0 u0 x y z) (b.evalV f0 g0 u0 x y z)
  | .uc a b => ucV (a.evalV f0 g0 u0 x y z) (b.evalV f0 g0 u0 x y z)
  | .ec a b => ecV (a.evalV f0 g0 u0 x y z) (b.evalV f0 g0 u0 x y z)
private theorem Sym.evalV_nat {f0 g0 u0 x y z : V}
    (hf : NO E f0) (hg : NO E g0) (hu : NO E u0)
    (hx : NO E x) (hy : NO E y) (hz : NO E z) :
    ∀ s : Sym, NO E (s.evalV f0 g0 u0 x y z)
  | .vF0 => hf | .vG0 => hg | .vU0 => hu | .vX => hx | .vY => hy | .vZ => hz
  | .zero => zN | .one => nVN 1
  | .ic a b => icV_nat (a.evalV_nat hf hg hu hx hy hz) (b.evalV_nat hf hg hu hx hy hz)
  | .mc a b => mcV_nat (a.evalV_nat hf hg hu hx hy hz) (b.evalV_nat hf hg hu hx hy hz)
  | .uc a b => ucV_nat (a.evalV_nat hf hg hu hx hy hz) (b.evalV_nat hf hg hu hx hy hz)
  | .ec a b => ecV_nat (a.evalV_nat hf hg hu hx hy hz) (b.evalV_nat hf hg hu hx hy hz)
private inductive SymR2 where
  | w0 | w1 | w2
  deriving BEq
private def SymR2.evalV (w0 w1 w2 : V) : SymR2 → V
  | .w0 => w0 | .w1 => w1 | .w2 => w2
private structure SymState where
  stk : List Sym
  r2 : SymR2
  r3 : Sym
  r4 : Sym
  r5 : Sym
  r8 : Sym
  deriving BEq
private noncomputable def eStk (s0 f0 g0 u0 x y z : V) : List Sym → V
  | [] => s0
  | a :: rest => cV (a.evalV f0 g0 u0 x y z) (eStk s0 f0 g0 u0 x y z rest)
private theorem evalStackV_nat {s0 f0 g0 u0 x y z : V}
    (hs0 : NO E s0) (hf : NO E f0) (hg : NO E g0) (hu : NO E u0)
    (hx : NO E x) (hy : NO E y) (hz : NO E z) :
    ∀ l : List Sym, NO E (eStk s0 f0 g0 u0 x y z l)
  | [] => hs0
  | a :: rest => cVN (a.evalV_nat hf hg hu hx hy hz)
      (evalStackV_nat hs0 hf hg hu hx hy hz rest)
private noncomputable def SymState.toR
    (s0 w0 w1 w2 f0 g0 u0 x y z ctr : V) (st : SymState) : R9 V :=
  ⟨eStk s0 f0 g0 u0 x y z st.stk,
   st.r2.evalV w0 w1 w2,
   st.r3.evalV f0 g0 u0 x y z,
   st.r4.evalV f0 g0 u0 x y z,
   st.r5.evalV f0 g0 u0 x y z,
   zV, ctr,
   st.r8.evalV f0 g0 u0 x y z,
   zV⟩
private theorem SymState.toRN
    {s0 w0 w1 w2 f0 g0 u0 x y z ctr : V}
    (hs0 : NO E s0) (hw0 : NO E w0) (hw1 : NO E w1) (hw2 : NO E w2)
    (hf : NO E f0) (hg : NO E g0) (hu : NO E u0)
    (hx : NO E x) (hy : NO E y) (hz : NO E z) (hctr : NO E ctr)
    (st : SymState) : R9N E (st.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr) := by
  refine ⟨evalStackV_nat hs0 hf hg hu hx hy hz st.stk, ?_,
    st.r3.evalV_nat hf hg hu hx hy hz, st.r4.evalV_nat hf hg hu hx hy hz,
    st.r5.evalV_nat hf hg hu hx hy hz, zN, hctr,
    st.r8.evalV_nat hf hg hu hx hy hz, zN⟩
  cases hr2 : st.r2 <;> simp only [SymState.toR, hr2, SymR2.evalV] <;> assumption
private def sStp (op : BOp) (st : SymState) : Option SymState :=
  match op with
  | .pushR3 => some { st with stk := st.r3 :: st.stk, r3 := .zero }
  | .popPair4 =>
    match st.stk with
    | a :: rest => some { st with stk := rest, r3 := .ic a st.r3 }
    | [] => none
  | .copy3_4 =>
    match st.r3 with
    | .zero => some { st with r3 := st.r4 }
    | _ => none
  | .copy3_5 =>
    match st.r3 with
    | .zero => some { st with r3 := st.r5 }
    | _ => none
  | .copy3_8 =>
    match st.r3 with
    | .zero => some { st with r3 := st.r8 }
    | _ => none
  | .unpair2_8 =>
    match st.r2, st.r8 with
    | .w0, .vG0 => some { st with r2 := .w1, r8 := .vX }
    | _, _ => none
  | .unpair2_4 =>
    match st.r2, st.r4 with
    | .w1, .vU0 => some { st with r2 := .w2, r4 := .vY }
    | _, _ => none
  | .inc3 k =>
    match st.r3, k with
    | .zero, 1 => some { st with r3 := .one }
    | .ic a b, 1 => some { st with r3 := .mc a b }
    | .ic a b, 2 => some { st with r3 := .uc b a }
    | .ic a b, 3 => some { st with r3 := .ec a b }
    | _, _ => none
private def sRun : List BOp → SymState → Option SymState
  | [], st => some st
  | op :: ops, st =>
    match sStp op st with
    | some st' => sRun ops st'
    | none => none
private theorem sStpS (hRM : InternalRegMachine E)
    (op : BOp) (p1 p2 : List Bool) (st1 st2 : SymState)
    (hc : chkBOp p1 op = some p2) (hs : sStp op st1 = some st2) (hl : p1.length = 42) :
    p2.length = 42 ∧
    ∀ s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr,
      NO E s0 → NO E w0 → NO E w1 → NO E w2 →
      NO E f0 → NO E g0 → NO E u0 →
      NO E x → NO E y → NO E z → NO E ctr →
      Cantor E dx w1 w0 → Add E g0 dx x → Cantor E dy w2 w1 → Add E u0 dy y →
      RR E p1 (st1.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
        p2 (st2.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr) := by
  cases op with
  | pushR3 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs; injection hs with hst; subst hst
    obtain ⟨hl2, hr⟩ := cP3S hRM hc hl
    refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
    have hN := st1.toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
    exact hr _ _ _ _ _ _ _ _ hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1 hN.2.2.2.2.2.2.1 hN.2.2.2.2.2.2.2.1
      (cVS hN.2.2.1 hN.1)
  | popPair4 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases stk with
    | nil => simp at hs
    | cons a rest =>
      injection hs with hst; subst hst
      obtain ⟨hl2, hr⟩ := cPP4S hRM hc hl
      refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
      have haN := a.evalV_nat hf hg hu hx hy hz
      have hrestN := evalStackV_nat hs0 hf hg hu hx hy hz rest
      have hr2N : NO E (r2.evalV w0 w1 w2) := by cases r2 <;> assumption
      have hr3N := r3.evalV_nat hf hg hu hx hy hz
      exact hr _ _ _ _ _ _ _ _ _ _ haN hrestN hr2N hr3N (r4.evalV_nat hf hg hu hx hy hz)
        (r5.evalV_nat hf hg hu hx hy hz) hctr (r8.evalV_nat hf hg hu hx hy hz)
        (cVS haN hrestN) (icV_spec haN hr3N)
  | copy3_4 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases r3 <;> try (simp at hs)
    subst hs
    obtain ⟨_, hl2, hr⟩ := cC3S hRM (by decide) (by decide) hc hl
    refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
    have hN := (SymState.mk stk r2 .zero r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
    have r := hr _ hN rfl
    simp only [SymState.toR, Sym.evalV, regGetV, regSetV] at r ⊢
    rwa [zaV _ (r4.evalV_nat hf hg hu hx hy hz)] at r
  | copy3_5 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases r3 <;> try (simp at hs)
    subst hs
    obtain ⟨_, hl2, hr⟩ := cC3S hRM (by decide) (by decide) hc hl
    refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
    have hN := (SymState.mk stk r2 .zero r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
    have r := hr _ hN rfl
    simp only [SymState.toR, Sym.evalV, regGetV, regSetV] at r ⊢
    rwa [zaV _ (r5.evalV_nat hf hg hu hx hy hz)] at r
  | copy3_8 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases r3 <;> try (simp at hs)
    subst hs
    obtain ⟨_, hl2, hr⟩ := cC3S hRM (by decide) (by decide) hc hl
    refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
    have hN := (SymState.mk stk r2 .zero r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
    have r := hr _ hN rfl
    simp only [SymState.toR, Sym.evalV, regGetV, regSetV] at r ⊢
    rwa [zaV _ (r8.evalV_nat hf hg hu hx hy hz)] at r
  | unpair2_8 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases r2 <;> try (simp at hs)
    cases r8 <;> try (simp at hs)
    subst hs
    obtain ⟨_, _, hl2, hr⟩ := cUS hRM (by decide) (by decide) (by decide) (by decide) (by decide) hc hl
    refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx haddx _ _ => ?_⟩
    have hN := (SymState.mk stk .w0 r3 r4 r5 .vG0).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
    have r := hr _ dx w1 hN rfl rfl hcx
    simp only [SymState.toR, SymR2.evalV, Sym.evalV, regGetV, regSetV] at r ⊢
    have hxeq : aV g0 dx = x := ((aIff hg hcx.1).mp haddx).symm
    rwa [hxeq] at r
  | unpair2_4 =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases r2 <;> try (simp at hs)
    cases r4 <;> try (simp at hs)
    subst hs
    obtain ⟨_, _, hl2, hr⟩ := cUS hRM (by decide) (by decide) (by decide) (by decide) (by decide) hc hl
    refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ hcy haddy => ?_⟩
    have hN := (SymState.mk stk .w1 r3 .vU0 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
    have r := hr _ dy w2 hN rfl rfl hcy
    simp only [SymState.toR, SymR2.evalV, Sym.evalV, regGetV, regSetV] at r ⊢
    have hyeq : aV u0 dy = y := ((aIff hu hcy.1).mp haddy).symm
    rwa [hyeq] at r
  | inc3 k =>
    simp only [chkBOp] at hc; simp only [sStp] at hs
    obtain ⟨hl2, hr⟩ := chkIncN_sound hRM k p1 2 p2 (by omega) hc hl
    rcases st1 with ⟨stk, r2, r3, r4, r5, r8⟩
    cases r3 with
    | zero =>
      cases k with
      | zero => simp at hs
      | succ k' =>
        cases k' with
        | zero =>
          injection hs with hst; subst hst
          refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
          have hN := (SymState.mk stk r2 .zero r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
          have r := hr _ hN
          simp only [SymState.toR, Sym.evalV, regGetV, regSetV] at r ⊢
          rwa [zaV _ (nVN 1)] at r
        | succ _ => simp at hs
    | ic a b =>
      cases k with
      | zero => simp at hs
      | succ k1 =>
        cases k1 with
        | zero =>
          injection hs with hst; subst hst
          refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
          have hN := (SymState.mk stk r2 (.ic a b) r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
          have r := hr _ hN
          simp only [SymState.toR, Sym.evalV, regGetV, regSetV, mcV] at r ⊢
          have hicN := icV_nat (a.evalV_nat hf hg hu hx hy hz) (b.evalV_nat hf hg hu hx hy hz)
          rw [show nV 1 = sV (zV) from rfl,
            aVs hicN (zN), aVz hicN] at r
          exact r
        | succ k2 =>
          cases k2 with
          | zero =>
            injection hs with hst; subst hst
            refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
            have hN := (SymState.mk stk r2 (.ic a b) r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
            have r := hr _ hN
            simpa only [SymState.toR, Sym.evalV, regGetV, regSetV, ucV] using r
          | succ k3 =>
            cases k3 with
            | zero =>
              injection hs with hst; subst hst
              refine ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr _ _ _ _ => ?_⟩
              have hN := (SymState.mk stk r2 (.ic a b) r4 r5 r8).toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr
              have r := hr _ hN
              simpa only [SymState.toR, Sym.evalV, regGetV, regSetV, ecV] using r
            | succ _ => simp at hs
    | vF0 | vG0 | vU0 | vX | vY | vZ | one | mc _ _ | uc _ _ | ec _ _ => simp at hs
private theorem sRunS (hRM : InternalRegMachine E) :
    ∀ ops (p1 p2 : List Bool) st1 st2,
      chkBOps p1 ops = some p2 → sRun ops st1 = some st2 → p1.length = 42 →
      p2.length = 42 ∧
      ∀ s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr,
        NO E s0 → NO E w0 → NO E w1 → NO E w2 →
        NO E f0 → NO E g0 → NO E u0 →
        NO E x → NO E y → NO E z → NO E ctr →
        Cantor E dx w1 w0 → Add E g0 dx x → Cantor E dy w2 w1 → Add E u0 dy y →
        RR E p1 (st1.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
          p2 (st2.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
  | [], p1, p2, st1, st2, hc, hs, hl => by
    unfold chkBOps at hc; unfold sRun at hs
    injection hc with hp; subst hp; injection hs with hst; subst hst
    exact ⟨hl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => regReachV_refl _ _⟩
  | op :: ops, p1, p2, st1, st2, hc, hs, hl => by
    unfold chkBOps at hc; unfold sRun at hs
    cases h1 : chkBOp p1 op with
    | none => simp [h1] at hc
    | some pm =>
    rw [h1] at hc; dsimp only at hc
    cases h2 : sStp op st1 with
    | none => simp [h2] at hs
    | some stm =>
    rw [h2] at hs; dsimp only at hs
    obtain ⟨hlm, rm⟩ := sStpS hRM op p1 pm st1 stm h1 h2 hl
    obtain ⟨hl2, r2⟩ := sRunS hRM ops pm p2 stm st2 hc hs hlm
    exact ⟨hl2, fun s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay =>
      rT
        (rm s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay)
        (r2 s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay)⟩
private theorem symRun_to_sound (hRM : InternalRegMachine E)
    (ops : List BOp) (p1 p2 : List Bool) (st1 st2 : SymState)
    (hc : chkBOpsTo p1 ops p2 = true) (hs : sRun ops st1 = some st2) (hl1 : p1.length = 42) :
    ∀ s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr,
      NO E s0 → NO E w0 → NO E w1 → NO E w2 →
      NO E f0 → NO E g0 → NO E u0 →
      NO E x → NO E y → NO E z → NO E ctr →
      Cantor E dx w1 w0 → Add E g0 dx x → Cantor E dy w2 w1 → Add E u0 dy y →
      RR E p1 (st1.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
        p2 (st2.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr) := by
  unfold chkBOpsTo at hc
  cases h : chkBOps p1 ops with
  | none => rw [h] at hc; contradiction
  | some pm =>
  rw [h] at hc; dsimp only at hc
  obtain ⟨hlm, hr⟩ := sRunS hRM ops p1 pm st1 st2 h hs hl1
  obtain ⟨_, hgo⟩ := rGS hRM 25 pm p2 hc hlm
  intro s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay
  exact rT
    (hr s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay)
    (hgo _ (st2.toRN hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr))
private theorem symRun_append : ∀ ops1 ops2 st1 st3,
    sRun (ops1 ++ ops2) st1 = some st3 →
    ∃ st2, sRun ops1 st1 = some st2 ∧ sRun ops2 st2 = some st3
  | [], _, st1, _, h => ⟨st1, rfl, h⟩
  | op :: ops1, ops2, st1, st3, h => by
    simp only [List.cons_append, sRun] at h
    rw [sRun]
    cases hs : sStp op st1 with
    | none => simp [hs] at h
    | some stm => rw [hs] at h; dsimp only at h ⊢; exact symRun_append ops1 ops2 stm st3 h
private theorem symRun_split (hRM : InternalRegMachine E)
    {ops1 ops2 : List BOp} {p1 p2 p3 : List Bool} {st1 st3 : SymState}
    (hc1 : chkBOpsTo p1 ops1 p2 = true) (hl1 : p1.length = 42)
    (hrest : ∀ st2, sRun ops2 st2 = some st3 →
      ∀ s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr,
        NO E s0 → NO E w0 → NO E w1 → NO E w2 →
        NO E f0 → NO E g0 → NO E u0 →
        NO E x → NO E y → NO E z → NO E ctr →
        Cantor E dx w1 w0 → Add E g0 dx x → Cantor E dy w2 w1 → Add E u0 dy y →
        RR E p2 (st2.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
          p3 (st3.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr))
    (hs : sRun (ops1 ++ ops2) st1 = some st3) :
    ∀ s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr,
      NO E s0 → NO E w0 → NO E w1 → NO E w2 →
      NO E f0 → NO E g0 → NO E u0 →
      NO E x → NO E y → NO E z → NO E ctr →
      Cantor E dx w1 w0 → Add E g0 dx x → Cantor E dy w2 w1 → Add E u0 dy y →
      RR E p1 (st1.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
        p3 (st3.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr) := by
  obtain ⟨st2, hs1, hs2⟩ := symRun_append ops1 ops2 st1 st3 hs
  intro s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay
  exact rT
    (symRun_to_sound hRM ops1 p1 p2 st1 st2 hc1 hs1 hl1 s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay)
    (hrest st2 hs2 s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr hs0 hw0 hw1 hw2 hf hg hu hx hy hz hctr hcx hax hcy hay)
private def allBOps : List BOp :=
  bopsChunk0 ++ (bopsChunk1 ++ (bopsChunk2 ++ (bopsChunk3 ++ (bopsChunk4 ++
  (bopsChunk5 ++ (bopsChunk6 ++ (bopsChunk7 ++ (bopsChunk8 ++ (bopsChunk9 ++
  (bopsChunk10 ++ (bopsChunk11 ++ (bopsChunk12 ++ (bopsChunk13 ++ (bopsChunk14 ++
  (bopsChunk15 ++ (bopsChunk16 ++ (bopsChunk17 ++ bopsChunk18)))))))))))))))))
private def sNc (B : Sym) : Sym := .ic B .one
private def sRho8 (a b c u : Sym) : Sym := .ic (.ic (.ic c u) a) (.ic (.ic a c) (.ic b c))
private def sHead1 (x y : Sym) : Sym := .ic (sNc (.uc y (sNc (.uc y x)))) x
private def sHead2 (x y z : Sym) : Sym := .ic (.uc y (.uc z x)) (.uc z (.uc y x))
private def sHead3 (x y z : Sym) : Sym := .ic (.mc x y) (.ic (.ec x z) (.mc z y))
private def sHead4 (x y z : Sym) : Sym := .ic (.ec x y) (.ic (.mc z x) (.mc z y))
private def sHead5 (x y : Sym) : Sym := sNc (.uc y (sNc (.ec x y)))
private def sHead6 (x y z : Sym) : Sym := .ic (.uc y z) (.ic (.uc y (.ic z x)) (.uc y x))
private def sGateG (a b c : Sym) : Sym :=
  let subBA := .uc c (.ic (.mc c b) (.mc c a))
  let stepEx := sNc (.uc a (.ic c (sNc (.mc a c))))
  let stepAll := .uc a (.ic c stepEx)
  let hullBody := sNc (.uc b (.ic c (sNc (.uc b (.ic subBA stepAll)))))
  let lhs := .uc a (.ic (.mc a c) hullBody)
  let rhs := sNc (.ic c (.mc a c))
  .ic lhs rhs
private def sGateF (a b c : Sym) : Sym :=
  let delta := .ic (.ec a b) (.uc c (.ec a b))
  let vax := .ic (.mc a b) (.uc c (.mc a b))
  let q := .uc c (sGateG a b c)
  sNc (.ic delta (.ic vax q))
private def initSym : SymState :=
  { stk := [], r2 := .w0, r3 := .vF0, r4 := .vU0, r5 := .vZ, r8 := .vG0 }
private def finalSym : SymState :=
  { stk := [sHead6 .vX .vY .vZ, sHead5 .vX .vY, sHead4 .vX .vY .vZ, sHead3 .vX .vY .vZ,
            sHead2 .vX .vY .vZ, sHead1 .vX .vY, sRho8 .vY .vZ .vX .vU0, .uc .vU0 .vG0, .vF0],
    r2 := .w2, r3 := sGateF .vX .vY .vZ, r4 := .vY, r5 := .vZ, r8 := .vX }
set_option maxRecDepth 8192 in
private theorem branchB_sym_ok : sRun allBOps initSym = some finalSym := rfl
private theorem bBBS (hRM : InternalRegMachine E) :
    ∀ s0 w0 w1 w2 f0 g0 u0 dx dy x y z ctr,
      NO E s0 → NO E w0 → NO E w1 → NO E w2 →
      NO E f0 → NO E g0 → NO E u0 →
      NO E x → NO E y → NO E z → NO E ctr →
      Cantor E dx w1 w0 → Add E g0 dx x → Cantor E dy w2 w1 → Add E u0 dy y →
      RR E (pB 149) (initSym.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr)
        (pB 12181) (finalSym.toR s0 w0 w1 w2 f0 g0 u0 x y z ctr) :=
  symRun_split hRM PalomarZF207.tm_bops_part1.1 (pB_length 149)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part1.2.1 (pB_length 1356437)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part1.2.2.1 (pB_length 56406677)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part1.2.2.2 (pB_length 98349717)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part2.1 (pB_length 192721557)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part2.2.1 (pB_length 701077)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part2.2.2.1 (pB_length 6926997)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part2.2.2.2 (pB_length 3912341)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part3.1 (pB_length 881301)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part3.2.1 (pB_length 6805)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part3.2.2.1 (pB_length 375445)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part3.2.2.2 (pB_length 90517)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part4.1 (pB_length 45461)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part4.2.1 (pB_length 2453)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part4.2.2.1 (pB_length 88469)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part4.2.2.2 (pB_length 80277)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part5.1 (pB_length 30101)
  (fun _ => symRun_split hRM PalomarZF207.tm_bops_part5.2.1 (pB_length 2965)
  (fun _ hs18 => symRun_to_sound hRM bopsChunk18 (pB 14229) (pB 12181) _ finalSym PalomarZF207.tm_bops_part5.2.2 hs18 (pB_length 14229)))))))))))))))))))
  branchB_sym_ok
private theorem sym_rho8_eq {f0 g0 u0 x y z r : V}
    (h : CalcRho8 E y z x u0 r) : (sRho8 .vY .vZ .vX .vU0).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, _, _, i1, i2, i3, i4, i5, h1, h2, h3, h4, h5, h6⟩
  dsimp only [sRho8, Sym.evalV]
  rw [icV_eq h1, icV_eq h2, icV_eq h3, icV_eq h4, icV_eq h5, icV_eq h6]
private theorem sym_head1_eq {f0 g0 u0 x y z r : V}
    (h : CalcHead1 E x y r) : (sHead1 .vX .vY).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, u1, n1, u2, n2, h1, h2, h3, h4, h5⟩
  dsimp only [sHead1, sNc, Sym.evalV]
  rw [ucV_eq h1, ncV_eq h2, ucV_eq h3, ncV_eq h4, icV_eq h5]
private theorem sym_head2_eq {f0 g0 u0 x y z r : V}
    (h : CalcHead2 E x y z r) : (sHead2 .vX .vY .vZ).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, u1, u2, u3, u4, h1, h2, h3, h4, h5⟩
  dsimp only [sHead2, Sym.evalV]
  rw [ucV_eq h1, ucV_eq h2, ucV_eq h3, ucV_eq h4, icV_eq h5]
private theorem sym_head3_eq {f0 g0 u0 x y z r : V}
    (h : CalcHead3 E x y z r) : (sHead3 .vX .vY .vZ).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, m1, e1, m2, i1, h1, h2, h3, h4, h5⟩
  dsimp only [sHead3, Sym.evalV]
  rw [mcV_eq h1, ecV_eq h2, mcV_eq h3, icV_eq h4, icV_eq h5]
private theorem sym_head4_eq {f0 g0 u0 x y z r : V}
    (h : CalcHead4 E x y z r) : (sHead4 .vX .vY .vZ).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, e1, m1, m2, i1, h1, h2, h3, h4, h5⟩
  dsimp only [sHead4, Sym.evalV]
  rw [ecV_eq h1, mcV_eq h2, mcV_eq h3, icV_eq h4, icV_eq h5]
private theorem sym_head5_eq {f0 g0 u0 x y z r : V}
    (h : CalcHead5 E x y r) : (sHead5 .vX .vY).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, e1, n1, u1, h1, h2, h3, h4⟩
  dsimp only [sHead5, sNc, Sym.evalV]
  rw [ecV_eq h1, ncV_eq h2, ucV_eq h3, ncV_eq h4]
private theorem sym_head6_eq {f0 g0 u0 x y z r : V}
    (h : CalcHead6 E x y z r) : (sHead6 .vX .vY .vZ).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, u1, i1, u2, u3, i2, h1, h2, h3, h4, h5, h6⟩
  dsimp only [sHead6, Sym.evalV]
  rw [ucV_eq h1, icV_eq h2, ucV_eq h3, ucV_eq h4, icV_eq h5, icV_eq h6]
private theorem sym_gateG_eq {f0 g0 u0 x y z r : V}
    (h : CalcGateG E x y z r) : (sGateG .vX .vY .vZ).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, m1, m2, i1, subBA, m3, n1, i2, u1, stepEx, i3, stepAll, i4, u2, n2, i5, u3, hullBody, i6, lhs, i7, rhs,
    hm1, hm2, hi1, hsubBA, hm3, hn1, hi2, hu1, hstepEx, hi3, hstepAll, hi4, hu2, hn2, hi5, hu3, hhullBody, hi6, hlhs, hi7, hrhs, hres⟩
  dsimp only [sGateG, sNc, Sym.evalV]
  rw [mcV_eq hm1, mcV_eq hm2, icV_eq hi1, ucV_eq hsubBA,
    mcV_eq hm3, ncV_eq hn1, icV_eq hi2, ucV_eq hu1, ncV_eq hstepEx,
    icV_eq hi3, ucV_eq hstepAll, icV_eq hi4, ucV_eq hu2, ncV_eq hn2,
    icV_eq hi5, ucV_eq hu3, ncV_eq hhullBody, icV_eq hi6, ucV_eq hlhs,
    icV_eq hi7, ncV_eq hrhs, icV_eq hres]
private theorem sym_gateF_eq {f0 g0 u0 x y z r : V}
    (h : CalcGateF E x y z r) : (sGateF .vX .vY .vZ).evalV f0 g0 u0 x y z = r := by
  rcases h with ⟨_, _, _, _, _, e1, ue1, delta, m1, um1, vax, g, q, iq, idq,
    he1, hue1, hdelta, hm1, hum1, hvax, hg, hq, hiq, hidq, hres⟩
  dsimp only [sGateF, sNc, Sym.evalV]
  rw [ecV_eq he1, ucV_eq hue1, icV_eq hdelta,
    mcV_eq hm1, ucV_eq hum1, icV_eq hvax,
    sym_gateG_eq hg, ucV_eq hq, icV_eq hiq, icV_eq hidq, ncV_eq hres]
private def chkBranchBTail (p : List Bool) : Bool :=
  match chkLin2 p 4 5 8 with
  | some pt1 =>
    match chkEq89 pt1 with
    | some (eqB1, neqB1) =>
      match chkZero eqB1 2 with
      | some z1 =>
        if reachesGoto 25 z1 neqB1 then
          match chkMove neqB1 8 5 with
          | some pt2 =>
            match chkMove pt2 7 3 with
            | some pt3 =>
              match chkEq89 pt3 with
              | some (eqB2, neqB2) =>
                if reachesGoto 25 neqB2 (pB 1) then
                  match chkZero eqB2 2 with
                  | some z2 => reachesGoto 25 z2 (pB 1)
                  | none => false
                else false
              | none => false
            | none => false
          | none => false
        else false
      | none => false
    | none => false
  | none => false
set_option maxRecDepth 8192 in
private theorem branchBTail_ok : chkBranchBTail (pB 12181) = true := rfl
private theorem bBS (hRM : InternalRegMachine E)
    {s0 w0 w1 w2 f0 g0 u0 dx dy x y opZ ctr uc r8 h1 h2 h3 h4 h5 h6 s1 s2 s3 s4 s5 s6 s7 s8 s9 top : V}
    (hs0N : NO E s0) (hw0N : NO E w0) (hf0N : NO E f0) (hg0N : NO E g0)
    (hu0N : NO E u0) (hopZN : NO E opZ) (hctrN : NO E ctr)
    (hcx : Cantor E dx w1 w0) (hcy : Cantor E dy w2 w1) (haddx : Add E g0 dx x) (haddy : Add E u0 dy y)
    (huc : CalcUc E u0 g0 uc) (hr8 : CalcRho8 E y opZ x u0 r8)
    (hh1 : CalcHead1 E x y h1) (hh2 : CalcHead2 E x y opZ h2) (hh3 : CalcHead3 E x y opZ h3)
    (hh4 : CalcHead4 E x y opZ h4) (hh5 : CalcHead5 E x y h5) (hh6 : CalcHead6 E x y opZ h6)
    (hc1 : Cantor E f0 s0 s1) (hc2 : Cantor E uc s1 s2) (hc3 : Cantor E r8 s2 s3)
    (hc4 : Cantor E h1 s3 s4) (hc5 : Cantor E h2 s4 s5) (hc6 : Cantor E h3 s5 s6)
    (hc7 : Cantor E h4 s6 s7) (hc8 : Cantor E h5 s7 s8) (hc9 : Cantor E h6 s8 s9)
    (htop : (opZ ≠ x ∧ opZ ≠ y ∧ CalcGateF E x y opZ top) ∨ ((opZ = x ∨ opZ = y) ∧ Empty E top)) :
    RR E (pB 149) ⟨s0, w0, f0, u0, opZ, zV, ctr, g0, zV⟩
      (pB 1) ⟨s9, w2, top, zV, zV, zV, ctr, zV, zV⟩ := by
  have hxN := haddx.2.2.1; have hyN := haddy.2.2.1
  have hw1N := hcx.2.1; have hw2N := hcy.2.1; have hzN : NO E zV := zN
  have hrb := bBBS hRM s0 w0 w1 w2 f0 g0 u0 dx dy x y opZ ctr
    hs0N hw0N hw1N hw2N hf0N hg0N hu0N hxN hyN hopZN hctrN hcx haddx hcy haddy
  have hstk : eStk s0 f0 g0 u0 x y opZ finalSym.stk = s9 := by
    dsimp only [finalSym, eStk, Sym.evalV]
    rw [cVEq hc1, ucV_eq huc, cVEq hc2,
      sym_rho8_eq hr8, cVEq hc3,
      sym_head1_eq hh1, cVEq hc4,
      sym_head2_eq hh2, cVEq hc5,
      sym_head3_eq hh3, cVEq hc6,
      sym_head4_eq hh4, cVEq hc7,
      sym_head5_eq hh5, cVEq hc8,
      sym_head6_eq hh6, cVEq hc9]
  have hgfN : NO E ((sGateF .vX .vY .vZ).evalV f0 g0 u0 x y opZ) :=
    (sGateF .vX .vY .vZ).evalV_nat hf0N hg0N hu0N hxN hyN hopZN
  have hrb' : RR E (pB 149) ⟨s0, w0, f0, u0, opZ, zV, ctr, g0, zV⟩
      (pB 12181) ⟨s9, w2, (sGateF .vX .vY .vZ).evalV f0 g0 u0 x y opZ, y, opZ, zV, ctr, x, zV⟩ := by
    dsimp only [initSym, SymState.toR, SymR2.evalV] at hrb
    rw [hstk] at hrb
    dsimp only [finalSym, Sym.evalV, eStk] at hrb
    exact hrb
  generalize hgf_def : (sGateF .vX .vY .vZ).evalV f0 g0 u0 x y opZ = gf at hgfN hrb'
  have ht := branchBTail_ok; unfold chkBranchBTail at ht
  cases hlin : chkLin2 (pB 12181) 4 5 8 with
  | none => simp [hlin] at ht
  | some pt1 =>
  rw [hlin] at ht; dsimp only at ht
  cases heq1 : chkEq89 pt1 with
  | none => simp [heq1] at ht
  | some p1p =>
  rcases p1p with ⟨eqB1, neqB1⟩; rw [heq1] at ht; dsimp only at ht
  cases hz1 : chkZero eqB1 2 with
  | none => simp [hz1] at ht
  | some z1 =>
  rw [hz1] at ht; dsimp only at ht
  have hz1e : reachesGoto 25 z1 neqB1 = true := by split at ht <;> first | assumption | contradiction
  rw [if_pos hz1e] at ht
  cases hm1 : chkMove neqB1 8 5 with
  | none => simp [hm1] at ht
  | some pt2 =>
  rw [hm1] at ht; dsimp only at ht
  cases hm2 : chkMove pt2 7 3 with
  | none => simp [hm2] at ht
  | some pt3 =>
  rw [hm2] at ht; dsimp only at ht
  cases heq2 : chkEq89 pt3 with
  | none => simp [heq2] at ht
  | some p2p =>
  rcases p2p with ⟨eqB2, neqB2⟩; rw [heq2] at ht; dsimp only at ht
  have hneq2e : reachesGoto 25 neqB2 (pB 1) = true := by split at ht <;> first | assumption | contradiction
  rw [if_pos hneq2e] at ht
  cases hz2 : chkZero eqB2 2 with
  | none => simp [hz2] at ht
  | some z2 =>
  rw [hz2] at ht; dsimp only at ht
  obtain ⟨_, _, _, hl1, rlin⟩ := cL2S hRM (by decide) (by decide) (by decide) hlin (pB_length 12181)
  obtain ⟨hleq1, hlneq1, req1, rneq1⟩ := cES hRM heq1 hl1
  obtain ⟨_, hlz1, rzero1⟩ := cZS hRM hz1 hleq1
  obtain ⟨_, hgo1⟩ := rGS hRM 25 z1 neqB1 hz1e hlz1
  obtain ⟨_, _, hl2, rmov1⟩ := cMS hRM (by decide) hm1 hlneq1
  obtain ⟨_, _, hl3, rmov2⟩ := cMS hRM (by decide) hm2 hl2
  obtain ⟨hleq2, hlneq2, req2, rneq2⟩ := cES hRM heq2 hl3
  obtain ⟨_, hlz2, rzero2⟩ := cZS hRM hz2 hleq2
  obtain ⟨_, hgo2n⟩ := rGS hRM 25 neqB2 (pB 1) hneq2e hlneq2
  obtain ⟨_, hgo2z⟩ := rGS hRM 25 z2 (pB 1) ht hlz2
  have hs9N := hc9.2.2.1
  have s_lin := rlin ⟨s9, w2, gf, y, opZ, zV, ctr, x, zV⟩ ⟨hs9N, hw2N, hgfN, hyN, hopZN, hzN, hctrN, hxN, hzN⟩
  simp only [regGetV, regSetV] at s_lin
  rw [zaV opZ hopZN] at s_lin
  have hstep1 : ∃ f1, NO E f1 ∧ ((x = opZ ∧ f1 = zV) ∨ (x ≠ opZ ∧ f1 = gf)) ∧
      RR E (pB 12181) ⟨s9, w2, gf, y, opZ, zV, ctr, x, zV⟩
        neqB1 ⟨s9, w2, f1, y, zV, opZ, ctr, zV, zV⟩ := by
    by_cases hxz : x = opZ
    · refine ⟨zV, hzN, Or.inl ⟨hxz, rfl⟩, ?_⟩
      have s_e := req1 ⟨s9, w2, gf, y, zV, opZ, ctr, x, opZ⟩ ⟨hs9N, hw2N, hgfN, hyN, hzN, hopZN, hctrN, hxN, hopZN⟩ hxz
      have s_z := rzero1 ⟨s9, w2, gf, y, zV, opZ, ctr, zV, zV⟩ ⟨hs9N, hw2N, hgfN, hyN, hzN, hopZN, hctrN, hzN, hzN⟩
      have rg1 := hgo1 ⟨s9, w2, zV, y, zV, opZ, ctr, zV, zV⟩ ⟨hs9N, hw2N, hzN, hyN, hzN, hopZN, hctrN, hzN, hzN⟩
      exact rT (rT (rT s_lin s_e) s_z) rg1
    · refine ⟨gf, hgfN, Or.inr ⟨hxz, rfl⟩, ?_⟩
      have s_n := rneq1 ⟨s9, w2, gf, y, zV, opZ, ctr, x, opZ⟩ ⟨hs9N, hw2N, hgfN, hyN, hzN, hopZN, hctrN, hxN, hopZN⟩ hxz
      exact rT s_lin s_n
  obtain ⟨f1, hf1N, hf1_spec, r_neq1⟩ := hstep1
  have s_m1 := rmov1 ⟨s9, w2, f1, y, zV, opZ, ctr, zV, zV⟩ ⟨hs9N, hw2N, hf1N, hyN, hzN, hopZN, hctrN, hzN, hzN⟩
  have s_m2 := rmov2 ⟨s9, w2, f1, y, zV, zV, ctr, zV, opZ⟩ ⟨hs9N, hw2N, hf1N, hyN, hzN, hzN, hctrN, hzN, hopZN⟩
  simp only [regGetV, regSetV] at s_m1 s_m2
  rw [zaV opZ hopZN] at s_m1
  rw [zaV y hyN] at s_m2
  by_cases hyz : y = opZ
  · have htop0 : top = zV := by
      rcases htop with ⟨_, hny, _⟩ | ⟨_, htope⟩
      · exact False.elim (hny hyz.symm)
      · exact emU htope (zE)
    rw [htop0]
    have s_e2 := req2 ⟨s9, w2, f1, zV, zV, zV, ctr, y, opZ⟩ ⟨hs9N, hw2N, hf1N, hzN, hzN, hzN, hctrN, hyN, hopZN⟩ hyz
    have s_z2 := rzero2 ⟨s9, w2, f1, zV, zV, zV, ctr, zV, zV⟩ ⟨hs9N, hw2N, hf1N, hzN, hzN, hzN, hctrN, hzN, hzN⟩
    have rg2 := hgo2z ⟨s9, w2, zV, zV, zV, zV, ctr, zV, zV⟩ ⟨hs9N, hw2N, hzN, hzN, hzN, hzN, hctrN, hzN, hzN⟩
    exact rT hrb'
      (rT (rT (rT (rT r_neq1 s_m1) s_m2) s_e2) (rT s_z2 rg2))
  · have hf1eq : f1 = top := by
      rcases hf1_spec with ⟨hxz, rfl⟩ | ⟨hxz, rfl⟩
      · rcases htop with ⟨hnx, _, _⟩ | ⟨_, htope⟩
        · exact False.elim (hnx hxz.symm)
        · exact (emU htope (zE)).symm
      · rcases htop with ⟨_, _, hgf_top⟩ | ⟨hxy, _⟩
        · rw [← hgf_def]; exact sym_gateF_eq hgf_top
        · rcases hxy with heq | heq
          · exact False.elim (hxz heq.symm)
          · exact False.elim (hyz heq.symm)
    have s_n2 := rneq2 ⟨s9, w2, f1, zV, zV, zV, ctr, y, opZ⟩ ⟨hs9N, hw2N, hf1N, hzN, hzN, hzN, hctrN, hyN, hopZN⟩ hyz
    have rg2 := hgo2n ⟨s9, w2, f1, zV, zV, zV, ctr, zV, zV⟩ ⟨hs9N, hw2N, hf1N, hzN, hzN, hzN, hctrN, hzN, hzN⟩
    rw [← hf1eq]
    exact rT hrb'
      (rT (rT (rT r_neq1 s_m1) s_m2) (rT s_n2 rg2))
private def chkBranchA (p : List Bool) : Bool :=
  match chkUnpair p 1 3 with
  | some pa1 =>
    match chkPushR3 pa1 with
    | some pa2 =>
      match chkCopy3 pa2 3 with
      | some pa3 =>
        match chkPopPair4 pa3 with
        | some pa4 =>
          match chkMove pa4 8 2 with
          | some pa5 =>
            match chkEq89 pa5 with
            | some (eqA, neqA) =>
              if reachesGoto 25 neqA (pB 1) then
                match chkPushR3 eqA with
                | some pa6 =>
                  match chkCopy3 pa6 3 with
                  | some pa7 => reachesGoto 25 pa7 (pB 1)
                  | none => false
                | none => false
              else false
            | none => false
          | none => false
        | none => false
      | none => false
    | none => false
  | none => false
set_option maxRecDepth 8192 in
private theorem branchA_ok : chkBranchA (pB 85) = true := rfl
private theorem bAS (hRM : InternalRegMachine E)
    {r0 w' r2 r3 ctr r7 b w2 B ic : V}
    (hr0N : NO E r0) (hw'N : NO E w') (hr2N : NO E r2) (hr3N : NO E r3)
    (hctrN : NO E ctr) (hr7N : NO E r7)
    (hcb : Cantor E b w2 w') (haddB : Add E r3 b B) (hic : CalcIc E r2 B ic) :
    (r7 = ic → ∀ s0, Cantor E (zV) r0 s0 →
      RR E (pB 85) ⟨r0, w', r2, r3, zV, zV, ctr, r7, zV⟩
        (pB 1) ⟨s0, w2, B, B, zV, zV, ctr, zV, zV⟩) ∧
    (r7 ≠ ic →
      RR E (pB 85) ⟨r0, w', r2, r3, zV, zV, ctr, r7, zV⟩
        (pB 1) ⟨r0, w2, zV, B, zV, zV, ctr, zV, zV⟩) := by
  have ht := branchA_ok; unfold chkBranchA at ht
  cases hu : chkUnpair (pB 85) 1 3 with
  | none => simp [hu] at ht
  | some pa1 =>
  rw [hu] at ht; dsimp only at ht
  cases hp : chkPushR3 pa1 with
  | none => simp [hp] at ht
  | some pa2 =>
  rw [hp] at ht; dsimp only at ht
  cases hc : chkCopy3 pa2 3 with
  | none => simp [hc] at ht
  | some pa3 =>
  rw [hc] at ht; dsimp only at ht
  cases hpop : chkPopPair4 pa3 with
  | none => simp [hpop] at ht
  | some pa4 =>
  rw [hpop] at ht; dsimp only at ht
  cases hm : chkMove pa4 8 2 with
  | none => simp [hm] at ht
  | some pa5 =>
  rw [hm] at ht; dsimp only at ht
  cases heq : chkEq89 pa5 with
  | none => simp [heq] at ht
  | some eqp =>
  rcases eqp with ⟨eqA, neqA⟩; rw [heq] at ht; dsimp only at ht
  have hneqe : reachesGoto 25 neqA (pB 1) = true := by split at ht <;> first | assumption | contradiction
  rw [if_pos hneqe] at ht
  cases hp2 : chkPushR3 eqA with
  | none => simp [hp2] at ht
  | some pa6 =>
  rw [hp2] at ht; dsimp only at ht
  cases hc2 : chkCopy3 pa6 3 with
  | none => simp [hc2] at ht
  | some pa7 =>
  rw [hc2] at ht; dsimp only at ht
  obtain ⟨_, _, hl1, ru⟩ := cUS hRM (by decide) (by decide) (by decide) (by decide) (by decide) hu (pB_length 85)
  obtain ⟨hl2, rp⟩ := cP3S hRM hp hl1
  obtain ⟨_, hl3, rc⟩ := cC3S hRM (by decide) (by decide) hc hl2
  obtain ⟨hl4, rpop⟩ := cPP4S hRM hpop hl3
  obtain ⟨_, _, hl5, rm⟩ := cMS hRM (by decide) hm hl4
  obtain ⟨hleq, hlneq, req, rneq⟩ := cES hRM heq hl5
  obtain ⟨_, hgoneq⟩ := rGS hRM 25 neqA (pB 1) hneqe hlneq
  obtain ⟨hl6, rp2⟩ := cP3S hRM hp2 hleq
  obtain ⟨_, hl7, rc2⟩ := cC3S hRM (by decide) (by decide) hc2 hl6
  obtain ⟨_, hgoeq⟩ := rGS hRM 25 pa7 (pB 1) ht hl7
  have hzN : NO E zV := zN
  have hBN := haddB.2.2.1; have hw2N := hcb.2.1
  have hBeq : aV r3 b = B := ((aIff hr3N hcb.1).mp haddB).symm
  have hicN : NO E ic := by rw [← icV_eq hic]; exact icV_nat hr2N hBN
  let cr20 := cV r2 r0
  have hcr20N := cVN hr2N hr0N
  have s1 := ru ⟨r0, w', r2, r3, zV, zV, ctr, r7, zV⟩ b w2 ⟨hr0N, hw'N, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩ rfl rfl hcb
  simp only [regGetV, regSetV] at s1; rw [hBeq] at s1
  have s2 := rp r0 w2 r2 B (zV) ctr r7 cr20 hr0N hw2N hr2N hBN hzN hctrN hr7N (cVS hr2N hr0N)
  have s3 := rc ⟨cr20, w2, zV, B, zV, zV, ctr, r7, zV⟩ ⟨hcr20N, hw2N, hzN, hBN, hzN, hzN, hctrN, hr7N, hzN⟩ rfl
  simp only [regGetV, regSetV] at s3; rw [zaV B hBN] at s3
  have s4 := rpop r2 r0 w2 B B (zV) ctr r7 cr20 ic hr2N hr0N hw2N hBN hBN hzN hctrN hr7N (cVS hr2N hr0N) hic
  have s5 := rm ⟨r0, w2, ic, B, zV, zV, ctr, r7, zV⟩ ⟨hr0N, hw2N, hicN, hBN, hzN, hzN, hctrN, hr7N, hzN⟩
  simp only [regGetV, regSetV] at s5; rw [zaV ic hicN] at s5
  have hpre := rT (rT (rT (rT s1 s2) s3) s4) s5
  constructor
  · intro hmp s0 hs0c
    have s6 := req ⟨r0, w2, zV, B, zV, zV, ctr, r7, ic⟩ ⟨hr0N, hw2N, hzN, hBN, hzN, hzN, hctrN, hr7N, hicN⟩ hmp
    have s7 := rp2 r0 w2 (zV) B (zV) ctr (zV) s0 hr0N hw2N hzN hBN hzN hctrN hzN hs0c
    have s8 := rc2 ⟨s0, w2, zV, B, zV, zV, ctr, zV, zV⟩ ⟨hs0c.2.2.1, hw2N, hzN, hBN, hzN, hzN, hctrN, hzN, hzN⟩ rfl
    simp only [regGetV, regSetV] at s8; rw [zaV B hBN] at s8
    have rg := hgoeq ⟨s0, w2, B, B, zV, zV, ctr, zV, zV⟩ ⟨hs0c.2.2.1, hw2N, hBN, hBN, hzN, hzN, hctrN, hzN, hzN⟩
    exact rT (rT (rT (rT hpre s6) s7) s8) rg
  · intro hmp
    have s6 := rneq ⟨r0, w2, zV, B, zV, zV, ctr, r7, ic⟩ ⟨hr0N, hw2N, hzN, hBN, hzN, hzN, hctrN, hr7N, hicN⟩ hmp
    have rg := hgoneq ⟨r0, w2, zV, B, zV, zV, ctr, zV, zV⟩ ⟨hr0N, hw2N, hzN, hBN, hzN, hzN, hctrN, hzN, hzN⟩
    exact rT (rT hpre s6) rg
private def isHaltAct : DecodeAct → Bool
  | .halt => true
  | _ => false
private def chkTop0Halt : Bool :=
  match chkEq89 (pB 0) with
  | some (eq1, neq1) =>
    isHaltAct (decodeLBits (resolveGoto 25 eq1)) &&
    match chkUnpair neq1 0 7 with
    | some p => reachesGoto 25 p (pB 1)
    | none => false
  | none => false
private def chkTop1 : Bool :=
  match resolveStep 25 (pB 1) with
  | some (_, .dec k1 p_unp p_z0) =>
    if Nat.beq k1 1 then
      let p_unp0 := resolveGoto 25 p_unp
      match chkLin2 p_z0 6 1 8 with
      | some pz1 =>
        match chkInc pz1 6 with
        | some pz2 =>
          match chkMove pz2 6 8 with
          | some pz3 =>
            if reachesGoto 25 pz3 p_unp0 then
              match chkUnpair p_unp0 1 4 with
              | some p_br =>
                match resolveStep 25 p_br with
                | some (_, .dec k2 p_br2 p_c0) =>
                  if Nat.beq k2 4 then
                    match chkMove p_c0 8 2 with
                    | some pc1 =>
                      match chkCopy3 pc1 7 with
                      | some pc2 =>
                        match chkInc pc2 8 with
                        | some pc3 =>
                          if reachesGoto 25 pc3 (pB 0) then
                            match resolveStep 25 p_br2 with
                            | some (_, .dec k3 pB_ pA_) =>
                              Nat.beq k3 4 && reachesGoto 25 pA_ (pB 85) && reachesGoto 25 pB_ (pB 149)
                            | _ => false
                          else false
                        | none => false
                      | none => false
                    | none => false
                  else false
                | _ => false
              | none => false
            else false
          | none => false
        | none => false
      | none => false
    else false
  | _ => false
set_option maxRecDepth 8192 in
private theorem top0_halt_ok : chkTop0Halt = true := rfl
set_option maxRecDepth 8192 in
private theorem top1_ok : chkTop1 = true := rfl
private theorem main_loop_step (hRM : InternalRegMachine E) :
    InternalLoopStep E := by
  intro r0 r1 r2 r3 r6 r7 m t z code hr0N hr1N hr2N hr3N hr6N hr7N hmN htN hzE hmNE htNE hfc w ctr op w' hreload hcant
  have hzeq : z = zV := emU hzE (zE)
  subst hzeq
  have hzN : NO E zV := zN
  have ht1 := top1_ok; unfold chkTop1 at ht1
  cases hs1 : resolveStep 25 (pB 1) with
  | none => simp [hs1] at ht1
  | some res1 =>
  rcases res1 with ⟨p1_0, ins1⟩
  cases ins1 with
  | inc _ _ => simp [hs1] at ht1
  | dec k1 p_unp p_z0 =>
  rw [hs1] at ht1; dsimp only at ht1
  have hk1 : Nat.beq k1 1 = true := by split at ht1 <;> first | assumption | contradiction
  rw [if_pos hk1] at ht1
  have hk1e : k1 = 1 := Nat.eq_of_beq_eq_true hk1; subst hk1e
  cases hlin : chkLin2 p_z0 6 1 8 with
  | none => simp [hlin] at ht1
  | some pz1 =>
  rw [hlin] at ht1; dsimp only at ht1
  cases hinc : chkInc pz1 6 with
  | none => simp [hinc] at ht1
  | some pz2 =>
  rw [hinc] at ht1; dsimp only at ht1
  cases hmov : chkMove pz2 6 8 with
  | none => simp [hmov] at ht1
  | some pz3 =>
  rw [hmov] at ht1; dsimp only at ht1
  have hpz3 : reachesGoto 25 pz3 (resolveGoto 25 p_unp) = true := by split at ht1 <;> first | assumption | contradiction
  rw [if_pos hpz3] at ht1
  cases hunp : chkUnpair (resolveGoto 25 p_unp) 1 4 with
  | none => simp [hunp] at ht1
  | some p_br =>
  rw [hunp] at ht1; dsimp only at ht1
  cases hs2 : resolveStep 25 p_br with
  | none => simp [hs2] at ht1
  | some res2 =>
  rcases res2 with ⟨pbr_0, ins2⟩
  cases ins2 with
  | inc _ _ => simp [hs2] at ht1
  | dec k2 p_br2 p_c0 =>
  rw [hs2] at ht1; dsimp only at ht1
  have hk2 : Nat.beq k2 4 = true := by split at ht1 <;> first | assumption | contradiction
  rw [if_pos hk2] at ht1
  have hk2e : k2 = 4 := Nat.eq_of_beq_eq_true hk2; subst hk2e
  cases hmc : chkMove p_c0 8 2 with
  | none => simp [hmc] at ht1
  | some pc1 =>
  rw [hmc] at ht1; dsimp only at ht1
  cases hcc : chkCopy3 pc1 7 with
  | none => simp [hcc] at ht1
  | some pc2 =>
  rw [hcc] at ht1; dsimp only at ht1
  cases hic : chkInc pc2 8 with
  | none => simp [hic] at ht1
  | some pc3 =>
  rw [hic] at ht1; dsimp only at ht1
  have hpc3 : reachesGoto 25 pc3 (pB 0) = true := by split at ht1 <;> first | assumption | contradiction
  rw [if_pos hpc3] at ht1
  cases hs3 : resolveStep 25 p_br2 with
  | none => simp [hs3] at ht1
  | some res3 =>
  rcases res3 with ⟨pbr2_0, ins3⟩
  cases ins3 with
  | inc _ _ => simp [hs3] at ht1
  | dec k3 pB_ pA_ =>
  rw [hs3] at ht1; dsimp only at ht1
  have h12 := Bool.and_eq_true_iff.mp ht1
  have h11 := Bool.and_eq_true_iff.mp h12.1
  have hk3e : k3 = 4 := Nat.eq_of_beq_eq_true h11.1; subst hk3e
  have hpAg := h11.2; have hpBg := h12.2
  obtain ⟨_, _, hl_unp, hl_z0, hr1_0, hnz1, hzr1⟩ := rSD hRM 25 (pB 1) p1_0 1 p_unp p_z0 hs1 (pB_length 1)
  obtain ⟨hl_unp0, hrg_unp⟩ := rGoS hRM 25 p_unp hl_unp
  obtain ⟨_, _, _, hl_z1, rlin⟩ := cL2S hRM (by decide) (by decide) (by decide) hlin hl_z0
  obtain ⟨_, hl_z2, rinc⟩ := cIS hRM hinc hl_z1
  obtain ⟨_, _, hl_z3, rmov⟩ := cMS hRM (by decide) hmov hl_z2
  obtain ⟨_, hgo_z3⟩ := rGS hRM 25 pz3 (resolveGoto 25 p_unp) hpz3 hl_z3
  obtain ⟨_, _, hl_br, runp⟩ := cUS hRM (by decide) (by decide) (by decide) (by decide) (by decide) hunp hl_unp0
  obtain ⟨_, _, hl_br2, hl_c0, hr2_0, hnz2, hzr2⟩ := rSD hRM 25 p_br pbr_0 4 p_br2 p_c0 hs2 hl_br
  obtain ⟨_, _, hl_c1, rmc⟩ := cMS hRM (by decide) hmc hl_c0
  obtain ⟨_, hl_c2, rcc⟩ := chkCopy3_sound_gen hRM (by decide) (by decide) hcc hl_c1
  obtain ⟨_, hl_c3, ric⟩ := cIS hRM hic hl_c2
  obtain ⟨_, hgo_c3⟩ := rGS hRM 25 pc3 (pB 0) hpc3 hl_c3
  obtain ⟨_, _, hl_pB, hl_pA, hr3_0, hnz3, hzr3⟩ := rSD hRM 25 p_br2 pbr2_0 4 pB_ pA_ hs3 hl_br2
  obtain ⟨_, hgo_pA⟩ := rGS hRM 25 pA_ (pB 85) hpAg hl_pA
  obtain ⟨_, hgo_pB⟩ := rGS hRM 25 pB_ (pB 149) hpBg hl_pB
  have hwN := hcant.2.2.1; have hopN := hcant.1; have hw'N := hcant.2.1
  have hctrN : NO E ctr := by
    rcases hreload with ⟨_, _, hs6⟩ | ⟨_, rfl⟩
    · exact nSuc hr6N hs6
    · exact hr6N
  have r_unp : RR E (pB 1) ⟨r0, r1, r2, r3, zV, zV, r6, r7, zV⟩
      (resolveGoto 25 p_unp) ⟨r0, w, r2, r3, zV, zV, ctr, r7, zV⟩ := by
    rcases hreload with ⟨hr1z, hwr6, hctr_s⟩ | ⟨hwr1, hctrr6⟩
    · have hr1eq := emU hr1z (zE)
      have hctreq := suU hctr_s (sVS r6)
      rw [hr1eq]
      have s0 := rT
        (hr1_0 ⟨r0, zV, r2, r3, zV, zV, r6, r7, zV⟩ ⟨hr0N, hzN, hr2N, hr3N, hzN, hzN, hr6N, hr7N, hzN⟩)
        (hzr1 ⟨r0, zV, r2, r3, zV, zV, r6, r7, zV⟩ ⟨hr0N, hzN, hr2N, hr3N, hzN, hzN, hr6N, hr7N, hzN⟩ (zE))
      have s1 := rlin ⟨r0, zV, r2, r3, zV, zV, r6, r7, zV⟩ ⟨hr0N, hzN, hr2N, hr3N, hzN, hzN, hr6N, hr7N, hzN⟩
      simp only [regGetV, regSetV] at s1; rw [zaV r6 hr6N] at s1
      have s2 := rinc ⟨r0, r6, r2, r3, zV, zV, zV, r7, r6⟩ ⟨hr0N, hr6N, hr2N, hr3N, hzN, hzN, hzN, hr7N, hr6N⟩
      simp only [regGetV, regSetV] at s2
      have s3 := rmov ⟨r0, r6, r2, r3, zV, zV, sV (zV), r7, r6⟩ ⟨hr0N, hr6N, hr2N, hr3N, hzN, hzN, sVN hzN, hr7N, hr6N⟩
      simp only [regGetV, regSetV] at s3
      have h1r6 : aV (sV (zV)) r6 = ctr := by
        rw [saV hzN r6 hr6N, zaV r6 hr6N, hctreq]
      rw [h1r6] at s3
      have rg := hgo_z3 ⟨r0, r6, r2, r3, zV, zV, ctr, r7, zV⟩ ⟨hr0N, hr6N, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩
      rw [hwr6]
      exact rT (rT (rT (rT s0 s1) s2) s3) rg
    · have s0 := rT
        (hr1_0 ⟨r0, r1, r2, r3, zV, zV, r6, r7, zV⟩ ⟨hr0N, hr1N, hr2N, hr3N, hzN, hzN, hr6N, hr7N, hzN⟩)
        (hnz1 ⟨r0, r1, r2, r3, zV, zV, r6, r7, zV⟩ w ⟨hr0N, hr1N, hr2N, hr3N, hzN, hzN, hr6N, hr7N, hzN⟩ hwr1)
      have rg := hrg_unp ⟨r0, w, r2, r3, zV, zV, r6, r7, zV⟩ ⟨hr0N, hwN, hr2N, hr3N, hzN, hzN, hr6N, hr7N, hzN⟩
      rw [hctrr6]
      exact rT s0 rg
  have s_unp := runp ⟨r0, w, r2, r3, zV, zV, ctr, r7, zV⟩ op w' ⟨hr0N, hwN, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩ rfl rfl hcant
  simp only [regGetV, regSetV] at s_unp; rw [zaV op hopN] at s_unp
  have r_br := rT r_unp s_unp
  have r_br0 := rT r_br (hr2_0 _ ⟨hr0N, hw'N, hr2N, hr3N, hopN, hzN, hctrN, hr7N, hzN⟩)
  refine ⟨?_, ?_, ?_⟩
  ·
    intro hop0 s27 one hs27 hone
    have hop0eq := emU hop0 (zE)
    have h1eq := nmU hone (nVnm 1)
    have hs27eq : aV r2 r7 = s27 := ((aIff hr2N hr7N).mp hs27).symm
    have hs27N := hs27.2.2.1
    have r_c0 := rT r_br0 (hzr2 _ ⟨hr0N, hw'N, hr2N, hr3N, hopN, hzN, hctrN, hr7N, hzN⟩ hop0)
    rw [hop0eq] at r_c0
    have s_mc := rmc ⟨r0, w', r2, r3, zV, zV, ctr, r7, zV⟩ ⟨hr0N, hw'N, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩
    simp only [regGetV, regSetV] at s_mc; rw [zaV r2 hr2N] at s_mc
    have s_cc := rcc ⟨r0, w', zV, r3, zV, zV, ctr, r7, r2⟩ ⟨hr0N, hw'N, hzN, hr3N, hzN, hzN, hctrN, hr7N, hr2N⟩
    simp only [regGetV, regSetV] at s_cc; rw [zaV r7 hr7N, hs27eq] at s_cc
    have s_ic := ric ⟨r0, w', r7, r3, zV, zV, ctr, s27, zV⟩ ⟨hr0N, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hs27N, hzN⟩
    simp only [regGetV, regSetV] at s_ic
    have h1succ : sV (zV) = one := h1eq.symm
    rw [h1succ] at s_ic
    have rg0 := hgo_c3 ⟨r0, w', r7, r3, zV, zV, ctr, s27, one⟩ ⟨hr0N, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hs27N, h1eq ▸ nVN 1⟩
    have r_top0 := rT (rT (rT (rT r_c0 s_mc) s_cc) s_ic) rg0
    have ht0 := top0_halt_ok; unfold chkTop0Halt at ht0
    cases heq0 : chkEq89 (pB 0) with
    | none => simp [heq0] at ht0
    | some eqp =>
    rcases eqp with ⟨eq1, neq1⟩; rw [heq0] at ht0; dsimp only at ht0
    have h0and := Bool.and_eq_true_iff.mp ht0
    have hhalt_bool := h0and.1; have hneq_part := h0and.2
    cases hu0 : chkUnpair neq1 0 7 with
    | none => simp [hu0] at hneq_part
    | some p_end =>
    rw [hu0] at hneq_part; dsimp only at hneq_part
    obtain ⟨hleq1, hlneq1, req0, rneq0⟩ := cES hRM heq0 (pB_length 0)
    obtain ⟨hleq1', hrgeq1⟩ := rGoS hRM 25 eq1 hleq1
    obtain ⟨_, _, hlend, ru0⟩ := cUS hRM (by decide) (by decide) (by decide) (by decide) (by decide) hu0 hlneq1
    obtain ⟨_, hgoend⟩ := rGS hRM 25 p_end (pB 1) hneq_part hlend
    have hdec_halt : decodeLBits (resolveGoto 25 eq1) = .halt := by
      cases hd : decodeLBits (resolveGoto 25 eq1) <;> rw [hd] at hhalt_bool <;> simp [isHaltAct] at hhalt_bool
    constructor
    · intro heq27
      have s_eq := req0 ⟨r0, w', r7, r3, zV, zV, ctr, s27, one⟩ ⟨hr0N, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hs27N, h1eq ▸ nVN 1⟩ heq27
      have rs_hN : R9N E ⟨r0, w', r7, r3, zV, zV, ctr, zV, zV⟩ :=
        ⟨hr0N, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hzN, hzN⟩
      have s_rg := hrgeq1 _ rs_hN
      have s_halt := (hRM (resolveGoto 25 eq1) _ hleq1' rs_hN).2.2.2 hdec_halt
      have hhalts := regHaltsV_of_reach (rT (rT r_top0 s_eq) s_rg) s_halt
      exact hhalts m t code hmNE htNE (bitsToNat_pB_1.symm ▸ hfc)
    · intro hne27 hd tl hctl
      have s_ne := rneq0 ⟨r0, w', r7, r3, zV, zV, ctr, s27, one⟩ ⟨hr0N, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hs27N, h1eq ▸ nVN 1⟩ hne27
      have s_u0 := ru0 ⟨r0, w', r7, r3, zV, zV, ctr, zV, zV⟩ hd tl ⟨hr0N, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hzN, hzN⟩ rfl rfl hctl
      simp only [regGetV, regSetV] at s_u0; rw [zaV hd hctl.1] at s_u0
      have rg_end := hgoend ⟨tl, w', r7, r3, zV, zV, ctr, hd, zV⟩ ⟨hctl.2.1, hw'N, hr7N, hr3N, hzN, hzN, hctrN, hctl.1, hzN⟩
      have r_all := rT (rT (rT r_top0 s_ne) s_u0) rg_end
      exact r_all m t code hmNE htNE (bitsToNat_pB_1.symm ▸ hfc)
  ·
    intro hop1 b w2 B ic hcb haddB hic
    rcases hop1 with ⟨z0, hz0, hz0s⟩
    have hz0eq := emU hz0 (zE); subst hz0eq
    have r_br2 := rT r_br0 (hnz2 _ (zV) ⟨hr0N, hw'N, hr2N, hr3N, hopN, hzN, hctrN, hr7N, hzN⟩ hz0s)
    have r_pA := rT (rT (rT r_br2
      (hr3_0 _ ⟨hr0N, hw'N, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩))
      (hzr3 _ ⟨hr0N, hw'N, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩ (zE)))
      (hgo_pA _ ⟨hr0N, hw'N, hr2N, hr3N, hzN, hzN, hctrN, hr7N, hzN⟩)
    obtain ⟨hAeq, hAne⟩ := bAS hRM hr0N hw'N hr2N hr3N hctrN hr7N hcb haddB hic
    constructor
    · intro hmp s0 hs0c
      exact (rT r_pA (hAeq hmp s0 hs0c)) m t code hmNE htNE (bitsToNat_pB_1.symm ▸ hfc)
    · intro hmp
      exact (rT r_pA (hAne hmp)) m t code hmNE htNE (bitsToNat_pB_1.symm ▸ hfc)
  ·
    intro opZ op1 hs1z hs2z x w1 y w2 X Y hcx hcy haddx haddy uc r8 h1 h2 h3 h4 h5 h6 s1 s2 s3 s4 s5 s6 s7 s8 s9 top huc hr8 hh1 hh2 hh3 hh4 hh5 hh6 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 htop
    have hopZN : NO E opZ := hr8.2.1
    have hop1N : NO E op1 := nSuc hopZN hs1z
    have r_br2 := rT r_br0 (hnz2 _ op1 ⟨hr0N, hw'N, hr2N, hr3N, hopN, hzN, hctrN, hr7N, hzN⟩ hs2z)
    have r_pB := rT (rT (rT r_br2
      (hr3_0 _ ⟨hr0N, hw'N, hr2N, hr3N, hop1N, hzN, hctrN, hr7N, hzN⟩))
      (hnz3 _ opZ ⟨hr0N, hw'N, hr2N, hr3N, hop1N, hzN, hctrN, hr7N, hzN⟩ hs1z))
      (hgo_pB _ ⟨hr0N, hw'N, hr2N, hr3N, hopZN, hzN, hctrN, hr7N, hzN⟩)
    have r_B := bBS hRM hr0N hw'N hr2N hr7N hr3N hopZN hctrN hcx hcy haddx haddy
      huc hr8 hh1 hh2 hh3 hh4 hh5 hh6 hc1 hc2 hc3 hc4 hc5 hc6 hc7 hc8 hc9 htop
    exact (rT r_pB r_B) m t code hmNE htNE (bitsToNat_pB_1.symm ▸ hfc)
end ZFModel
end SolInternalMacrosToLoop
theorem solution :
    ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
      PalomarZF207InternalRM.InternalRegMachine E →
      PalomarZF207InternalTM.InternalLoopStep E :=
  fun _ _ hNE hM hRM => @SolInternalMacrosToLoop.main_loop_step _ _ ⟨hM, hNE⟩ hRM
