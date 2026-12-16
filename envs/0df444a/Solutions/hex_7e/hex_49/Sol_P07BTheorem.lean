-- Prove2me | solution 1 for P07BTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:08:43.692438+00:00
-- url     : https://prove2.me/submissions/35ca5c50-5213-46c1-bdfa-228a7d13a806

module
public import Definitions.hex_d0.hex_d5.Def_P07BResult
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 900000
open AffinePaths AffinePaths.F Finset
namespace AffinePaths
variable {w n d e S B j r : ℕ} {X Y Z : Type}

theorem subst_subst (a : F w X) (f : X → F w Y) (g : Y → F w Z) :
    (a.bind f).bind g = a.bind (fun i => (f i).bind g) := by
  induction a with
  | var | bit => rfl
  | add a b ha hb | mul a b ha hb => simp only [F.bind, ha, hb]
  | dot a b ha hb => simp only [F.bind, ha, hb]

theorem subst_self (a : F w X) : a.bind var = a := by
  induction a with
  | var | bit => rfl
  | add a b ha hb | mul a b ha hb => simp only [F.bind, ha, hb]
  | dot a b ha hb => simp only [F.bind, ha, hb]

theorem subst_size (a : F w X) {f : X → F w Y} {M : ℕ}
    (hm : 1 ≤ M) (hf : ∀ i, (f i).sz ≤ M) : (a.bind f).sz ≤ a.sz * M := by
  induction a with
  | bit => simpa [F.bind,F.sz] using hm
  | var i => simpa [F.bind,F.sz] using hf i
  | add a b ha hb | mul a b ha hb =>
    simp only [F.bind,F.sz,add_mul,one_mul]
    omega
  | dot a b ha hb =>
    simp only [F.bind,F.sz,add_mul,one_mul,Finset.sum_mul]
    exact Nat.add_le_add hm (Finset.sum_le_sum fun i _ => by
      exact Nat.add_le_add (ha i) (hb i))

theorem replay {M L k : ℕ} {H : F w Y} {σ : X → F w Y}
    {a b : F w X} {G : Book w X} {D : Book w Y}
    (hM : 1 ≤ M) (hL : 1 ≤ L) (hB : 1 ≤ B) (h : S*M ≤ B)
    (hσ : ∀ i, (σ i).sz ≤ M) (p : Raw d S G k a b)
    (sup : ∀ x y, (x,y) ∈ G → Pr d B H D L (x.bind σ) (y.bind σ)) :
    Pr d B H D (k*L) (a.bind σ) (b.bind σ) := by
  induction p generalizing D with
  | given hg => rw [one_mul]; exact sup _ _ hg
  | refl => rw [one_mul]; exact .pad hL (.refl (by simpa [F.bind,F.sz] using hB))
  | step t f p q _ _ ih jh =>
    have a' := ih sup
    have b' := jh sup
    have u := (subst_size ((t.l 2).bind f) hM hσ).trans ((Nat.mul_le_mul_right M p).trans h)
    have v := (subst_size ((t.r 2).bind f) hM hσ).trans ((Nat.mul_le_mul_right M q).trans h)
    simp only [subst_subst] at a' b' u v ⊢
    exact .pad (by rw [add_mul, add_mul, one_mul];omega) (.step t _ u v a' b')
  | @save G k m x y a b _ _ ih jh =>
    rw [add_mul]
    refine .save (ih sup) (jh ?_)
    intro c f hcf
    rcases Set.mem_insert_iff.mp hcf with eq | mem
    · have := Prod.mk.inj eq
      rw [this.1, this.2]
      exact .pad hL (.useLine (Set.mem_insert ..))
    · exact .grow (Set.subset_insert ..) (sup c f mem)

theorem mklen (i : X) (a : K) : (mark (w:=w) i a).sz = 1 := by
  unfold mark; split <;> rfl

theorem plen (a : V n) (l : List (Fin n)) :
    (parity (w:=w) a l).sz = 2*l.length+1 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [parity,F.sz,mklen,ih,List.length_cons];omega

theorem rlen (a : V n) : (rep w a).sz = 2*n+1 := by
  simp [rep,plen]

theorem glen (l : List (V n)) : (guard w l).sz = 1 + l.length*(2*n+4) := by
  induction l with
  | nil => simp [guard,F.sz]
  | cons a l ih => simp only [guard,pin,F.sz,rlen,ih,List.length_cons,add_mul,one_mul];omega

theorem easyBox (w S : ℕ) : 10*(S+1)^2 ≤ box w S := by unfold box;omega

theorem roomSmall (hn : n ≤ S) : 4*n+4 ≤ box w S := by
  apply le_trans _ (easyBox w S);nlinarith

theorem guardSmall (hn : n ≤ S) (l : List (V n)) (hl : l.length ≤ S) :
    (guard w l).sz ≤ box w S := by
  rw [glen]
  apply le_trans _ (easyBox w S)
  have := Nat.mul_le_mul hl (show 2*n+4 ≤ 2*S+4 by omega)
  nlinarith

section parityProofs
variable {H : F w (Fin n)} {G : Book w (Fin n)}

theorem normAux (a b : V n) (l : List (Fin n)) (hl : l.length ≤ S) :
    Pr d (box w S) H G (2*l.length+1)
      (add (parity a l) (parity b l)) (parity (a+b) l) := by
  have h := roomSmall (w:=w) hl
  induction l with
  | nil => exact .plusBit _ _ (by omega)
  | cons j l ih =>
    simp only [List.length_cons] at hl h ⊢
    simp only [parity,Prod.snd_add,Pi.add_apply]
    refine .pad ?_ (.shuffle ?_ ?_ (.plusMark j _ _ (by omega)) (ih (by omega) (by omega)))
    · omega
    · simp only [F.sz,mklen,plen];omega
    · simp only [F.sz,mklen,plen];omega

theorem norm (hn : n ≤ S) (a b : V n) :
    Pr d (box w S) H G (2*n+1) (add (rep w a) (rep w b)) (rep w (a+b)) := by
  simpa only [rep,List.length_finRange] using
    (normAux (H:=H) (G:=G) (d:=d) a b (List.finRange n) (by simpa using hn : (List.finRange n).length ≤ S))

def con (n : ℕ) (z : K) : V n := (z,0)

theorem bitAux (z : K) (l : List (Fin n)) (hl : l.length ≤ S) :
    Pr d (box w S) H G (l.length+1) (parity (con n z) l) (bit z) := by
  have h := roomSmall (w:=w) hl
  induction l with
  | nil => exact .refl (by change 1 ≤ _;omega)
  | cons i l ih =>
    simp only [List.length_cons] at h hl ⊢
    have h0 : mark (w:=w) i ((con n z).2 i) = bit 0 := by simp [mark,con]
    rw [parity,h0]
    exact .strip (by simp only [F.sz,plen];omega) (ih (by omega) (by omega))

theorem toBit (hn : n ≤ S) (z : K) :
    Pr d (box w S) H G (n+1) (rep w (con n z)) (bit z) := by
  simpa only [rep,List.length_finRange] using
    (bitAux (H:=H) (G:=G) (d:=d) z (List.finRange n) (by simpa using hn : (List.finRange n).length ≤ S))

theorem toChoice (hn : n ≤ S) (z : K) (a : V n) :
    Pr d (box w S) H G (n+1) (rep w (pick z a)) (chooseBit z (rep w a)) := by
  unfold pick chooseBit
  split
  · exact toBit hn 0
  · exact .pad (by omega) (.refl (by rw [rlen]; have := roomSmall (w:=w) hn;omega))

theorem readFrom {l : List (V n)} {k : ℕ} {a : V n} (ha : a ∈ l)
    (p : Pr d (box w S) H G k (guard w l) (bit 1)) :
    Pr d (box w S) H G (k+l.length) (rep w a) (bit 0) := by
  induction l generalizing k with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hl
    · exact .pad (by simp only [List.length_cons];omega) (.right p)
    · exact .pad (by simp only [List.length_cons];omega) (ih hl (.left p))

end parityProofs

/-- F₂ separation in the augmented space. The extra coordinate is the
    constant term; a separator with last value zero is translated by one
    compatible point. -/
theorem zero_or_one : ∀ z : K, z = 0 ∨ z = 1 := by decide

theorem twice (z : K) : z + z = 0 := by
  rcases zero_or_one z with rfl | rfl <;> decide

def space (l : List (V n)) := Submodule.span K (Set.range (fun i : Fin l.length => l.get i))

theorem separate {l : List (V n)} {a : V n} (ha : a ∉ space l) :
    ∃ ψ : Dual n, ψ a ≠ 0 ∧ ∀ b ∈ l, ψ b = 0 := by
  obtain ⟨ψ,hψ,h⟩ := Submodule.exists_le_ker_of_notMem ha
  refine ⟨ψ,hψ,?_⟩
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hb
  exact h (Submodule.subset_span (Set.mem_range_self i))

theorem noBranch {l : List (V n)} (h : ¬ ∃ ψ, AtZero l ψ) : u n ∈ space l := by
  by_contra h0
  obtain ⟨ψ,hψ,q⟩ := separate h0
  exact h ⟨ψ,(zero_or_one _).resolve_left hψ,q⟩

theorem difference {l : List (V n)} (h : ∃ ψ, AtZero l ψ) {a : V n} {z : K}
    (ha : Fixed l a z) : a + con n z ∈ space l := by
  have hz : ∀ ψ, AtZero l ψ → ψ (a + con n z) = 0 := by
    intro ψ hp
    have eq : con n z = z • u n := by ext <;> simp [con,u]
    rw [map_add,ha ψ hp,eq,map_smul,hp.1,smul_eq_mul,mul_one,twice]
  by_contra bad
  obtain ⟨ψ,ne,hψ⟩ := separate bad
  rcases zero_or_one (ψ (u n)) with h0 | h1
  · obtain ⟨φ,hφ⟩ := h
    have hsum : AtZero l (φ+ψ) := by
      constructor
      · simp [h0,hφ.1]
      · intro b hb; simp [hφ.2 b hb,hψ b hb]
    have eq := hz _ hsum
    rw [LinearMap.add_apply,hz φ hφ,zero_add] at eq
    exact ne eq
  · exact ne (hz ψ ⟨h1,hψ⟩)

def charge (n m : ℕ) := n+1 + m*(m+2*n+3)

section path
variable {l : List (V n)} {h : F w (Fin n)}

theorem proveSum (hn : n ≤ S) (hl : l.length ≤ S) (c : Fin l.length → K)
    (s : Finset (Fin l.length)) :
    Pr d (box w S) (guard w l) ∅ (n+1+s.card*(l.length+2*n+3))
      (rep w (∑ i ∈ s, c i • l.get i)) (bit 0) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,card_empty,zero_mul,add_zero]; exact toBit hn 0
  | @insert i s his ih =>
    rw [sum_insert his,card_insert_of_notMem his]
    rcases zero_or_one (c i) with hc | hc
    · rw [hc,zero_smul,zero_add]
      exact .pad (by rw [add_mul, one_mul];omega) ih
    · rw [hc,one_smul]
      have fact : Pr d (box w S) (guard w l) ∅ (1+l.length) (rep w (l.get i)) (bit 0) :=
        readFrom (List.get_mem l i) (.guardTrue (guardSmall hn l hl))
      exact .pad (by rw [add_mul,one_mul];omega) (.sum0 fact ih (norm hn _ _))

theorem proveRow (hn : n ≤ S) (hl : l.length ≤ S) {a : V n} (ha : a ∈ space l) :
    Pr d (box w S) (guard w l) ∅ (charge n l.length) (rep w a) (bit 0) := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp ha
  simpa only [charge,card_univ,Fintype.card_fin] using
    (proveSum (w:=w) (d:=d) hn hl c univ)

theorem proveFixed (hn : n ≤ S) (hl : l.length ≤ S) (ok : ∃ ψ, AtZero l ψ)
    {a : V n} {z : K} (ha : Fixed l a z) :
    Pr d (box w S) (guard w l) ∅ (2*n+1+charge n l.length+1+(n+1)+1)
      (rep w a) (bit z) :=
  .trans (.cancel (norm hn a (con n z)) (proveRow hn hl (difference ok ha))) (toBit hn z)

def assign (w : ℕ) (s : Fin e → V n) : Base n e → F w (Fin n) :=
  Sum.elim var (fun i => rep w (s i))

theorem assignSize (hn : n ≤ S) (s : Fin e → V n) (i : Base n e) :
    (assign w s i).sz ≤ 2*S+1 := by
  cases i with
  | inl => change 1 ≤ _;omega
  | inr j => change (rep w (s j)).sz ≤ _; rw [rlen];omega

theorem buffer (hn : n ≤ S) (hl : l.length ≤ S) :
    charge n l.length + 10*n + 10 ≤ fuel S := by
  have := Nat.mul_le_mul hl (show l.length + 2*n+3 ≤ S+2*S+3 by omega)
  unfold charge fuel
  nlinarith

theorem gateLine (hn : n ≤ S) (hl : l.length ≤ S) (ok : ∃ ψ, AtZero l ψ)
    {s : Fin e → V n} {r : V n} {g : Gate n e} (hg : Local l s r g) :
    Pr d (box w S) (guard w l) ∅ (fuel S) (rep w r) ((gateRhs w g).bind (assign w s)) := by
  have hb := buffer hn hl
  have hs := roomSmall (w:=w) hn
  cases g with
  | source a =>
    change r = a at hg
    rw [hg,gateRhs,subst_subst]
    change Pr _ _ _ _ _ _ ((rep w a).bind var)
    rw [subst_self]
    exact .pad (by omega) (.refl (by rw [rlen];omega))
  | plus i j =>
    change r = s i + s j at hg
    rw [hg]
    exact .pad (by omega) (.sym (norm hn (s i) (s j)))
  | times i j =>
    change Pr _ _ _ _ _ _ (mul (rep w (s i)) (rep w (s j)))
    have hsize : (mul (rep w (s i)) (rep w (s j))).sz ≤ box w S := by
      rw [F.sz,rlen,rlen];omega
    obtain ⟨z,⟨h0,rfl⟩ | ⟨h1,rfl⟩ | ⟨h2,rfl⟩⟩ := hg
    · exact .pad (by omega) (.mulL hsize (proveFixed hn hl ok h0) (toChoice hn z _))
    · exact .pad (by omega) (.mulR hsize (proveFixed hn hl ok h1) (toChoice hn z _))
    · exact .pad (by omega) (.mulSame hsize (norm hn _ _) (proveFixed hn hl ok h2)
        (toChoice hn (1+z) _))
end path

section correctness

theorem bindEval (a : F w X) (f : X → F w Y) (ρ : Y → K) :
    (a.bind f).val ρ = a.val (fun i => (f i).val ρ) := by
  induction a with
  | bit | var => rfl
  | add _ _ x y | mul _ _ x y | dot _ _ x y => simp only [F.bind,F.val,x,y]

theorem both : ∀ a b : K, (a*b=1 ↔ a=1 ∧ b=1) := by decide

theorem dotTruth (a b : Row w X) (ρ : X → K) :
    (dot a b).val ρ = 1 ↔ ∃ j, (a j).val ρ = 1 ∧ (b j).val ρ = 1 := by
  simp only [F.val,sub_eq_self,prod_eq_zero_iff,mem_univ,true_and,sub_eq_zero]
  simp only [eq_comm (a:=(1:K)),both]

theorem assocTruth (a b : Mat w X) (z : Row w X) (i : Fin w) (ρ : X → K) :
    (mv (mm a b) z i).val ρ = (mv a (mv b z) i).val ρ := by
  apply (show ∀ x y : K, (x = 1 ↔ y = 1) → x=y by decide)
  simp only [mv,mm,dotTruth]
  constructor
  · rintro ⟨j,⟨k,h1,h2⟩,h3⟩;exact ⟨k,h1,j,h2,h3⟩
  · rintro ⟨k,h1,j,h2,h3⟩;exact ⟨j,⟨k,h1,h2⟩,h3⟩

theorem pinTruth (a b : F w X) (ρ : X → K) :
    (pin a b).val ρ = 1 ↔ a.val ρ = 1 ∧ b.val ρ = 0 := by
  exact (show ∀ x y : K, x*(y+1) = 1 ↔ x=1 ∧ y=0 by decide) _ _

theorem markEval (i : X) (z : K) (ρ : X → K) : (mark (w:=w) i z).val ρ = z*ρ i := by
  rcases zero_or_one z with rfl | rfl <;> simp [mark,F.val]

theorem pickEval (a : F w X) (z : K) (ρ : X → K) :
    (chooseBit z a).val ρ = z*a.val ρ := by
  rcases zero_or_one z with rfl | rfl <;> simp [chooseBit,F.val]

theorem sound {h a b : F w X} {G : Book w X} {m : ℕ} (p : Pr d B h G m a b)
    (ρ : X → K) (hp : h.val ρ = 1) (hs : ∀ x y, (x,y) ∈ G → x.val ρ = y.val ρ) :
    a.val ρ = b.val ρ := by
  induction p with
  | useLine hg => exact hs _ _ hg
  | refl => rfl
  | step t s _ _ _ _ l r =>
    have x := l hp hs
    have y := r hp hs
    simp only [bindEval] at x y ⊢
    exact t.truth _ x y
  | save _ _ l r =>
    apply r hp
    intro x y hg
    rcases Set.mem_insert_iff.mp hg with eq | mem
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq;exact l hp hs
    · exact hs x y mem
  | grow sub _ ih => exact ih hp (fun _ _ h => hs _ _ (sub h))
  | pad _ _ ih => exact ih hp hs
  | @split h a b x y _ _ _ _ _ _ _ _ flip l r =>
    have hh := flip hp hs
    rcases zero_or_one (x.val ρ) with z | z
    · exact l ((pinTruth h x ρ).mpr ⟨hp,z⟩) hs
    · apply r _ hs
      apply (pinTruth h y ρ).mpr;refine ⟨hp,?_⟩
      rw [← hh,F.val,F.val,z,twice]
  | sym _ ih => exact (ih hp hs).symm
  | trans _ _ l r => exact (l hp hs).trans (r hp hs)
  | guardTrue => exact hp
  | left _ ih => exact ((pinTruth _ _ ρ).mp (ih hp hs)).1
  | right _ ih => exact ((pinTruth _ _ ρ).mp (ih hp hs)).2
  | plusBit => rfl
  | plusMark => simp only [F.val,markEval,add_mul]
  | shuffle _ _ _ _ l r =>
    have hx := l hp hs
    have hy := r hp hs
    simp only [F.val] at hx hy ⊢
    rw [← hx,← hy];ring
  | strip _ _ ih => simp only [F.val,zero_add,ih hp hs]
  | sum0 _ _ _ l r t =>
    rw [← t hp hs];simp only [F.val,l hp hs,r hp hs,zero_add]
  | cancel _ _ l r =>
    exact (show ∀ x y : K, x+y=0 → x=y by decide) _ _ ((l hp hs).trans (r hp hs))
  | toggle _ _ _ l r => rw [← l hp hs];simp only [F.val,r hp hs]
  | absurd _ _ _ ih => exact False.elim (one_ne_zero (ih hp hs : (1:K) = 0))
  | mulL _ _ _ l r => rw [r hp hs,pickEval,F.val,l hp hs,F.val]
  | mulR _ _ _ l r => rw [r hp hs,pickEval,F.val,l hp hs,F.val,mul_comm]
  | mulSame _ _ _ _ l r s =>
    rw [s hp hs,pickEval,F.val]
    exact (show ∀ x y z : K, x+y=z → (1+z)*x=x*y by decide) _ _ _ ((l hp hs).trans (r hp hs))
  | assoc => exact assocTruth _ _ _ _ _

theorem sizes {h a b : F w X} {G : Book w X} {m : ℕ} (p : Pr d B h G m a b)
    (one : 1 ≤ B) (hg : h.sz ≤ B) (hs : ∀ x y, (x,y) ∈ G → x.sz ≤ B ∧ y.sz ≤ B) :
    a.sz ≤ B ∧ b.sz ≤ B := by
  induction p with
  | useLine h => exact hs _ _ h
  | refl h => exact ⟨h,h⟩
  | step _ _ a b => exact ⟨a,b⟩
  | save _ _ l r =>
    apply r hg
    intro x y h
    rcases Set.mem_insert_iff.mp h with eq | mem
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq;exact l hg hs
    · exact hs _ _ mem
  | grow sub _ ih => exact ih hg (fun _ _ h => hs _ _ (sub h))
  | pad _ _ ih => exact ih hg hs
  | split a _ _ _ _ _ l _ => exact l a hs
  | sym _ ih => exact (ih hg hs).symm
  | trans _ _ l r => exact ⟨(l hg hs).1,(r hg hs).2⟩
  | guardTrue => exact ⟨hg,one⟩
  | left _ ih | right _ ih =>
    have := (ih hg hs).1
    simp only [pin,F.sz] at this ⊢;omega
  | plusBit _ _ bound | plusMark _ _ _ bound => simp only [F.sz,mklen];omega
  | shuffle a b => exact ⟨a,b⟩
  | strip a _ ih => exact ⟨a,(ih hg hs).2⟩
  | sum0 _ _ _ _ _ t => exact ⟨(t hg hs).2,one⟩
  | cancel _ _ l _ =>
    have := (l hg hs).1
    rw [F.sz] at this;omega
  | toggle a _ _ l _ => exact ⟨a,(l hg hs).2⟩
  | absurd a b => exact ⟨a,b⟩
  | mulL b _ _ _ r | mulR b _ _ _ r => exact ⟨(r hg hs).1,b⟩
  | mulSame b _ _ _ _ _ r => exact ⟨(r hg hs).1,b⟩
  | assoc _ _ _ _ a b => exact ⟨a,b⟩

end correctness

section transfer

def RB (x : Row w X) (k : ℕ) := ∀ i, (x i).sz ≤ k
def MB (A : Mat w X) (k : ℕ) := ∀ i, RB (A i) k

theorem rbMono {a : Row w X} {m k : ℕ} (q : RB a m) (h : m ≤ k) : RB a k :=
  fun i => (q i).trans h

theorem mbMono {a : Mat w X} {m k : ℕ} (q : MB a m) (h : m ≤ k) : MB a k :=
  fun i => rbMono (q i) h

theorem fanPos (w : ℕ) : 1 ≤ fan w := by unfold fan;omega

theorem stretch (w k : ℕ) : k ≤ fan w * k := Nat.le_mul_of_pos_left k (fanPos w)

theorem dotSize {x y : Row w X} {k : ℕ} (ok : 1 ≤ k) (hx : RB x k) (hy : RB y k) :
    (dot x y).sz ≤ fan w * k := by
  rw [F.sz]
  have q : (∑ i, ((x i).sz+(y i).sz)) ≤ ∑ _i : Fin w, (k+k) :=
    sum_le_sum fun i _ => Nat.add_le_add (hx i) (hy i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at q
  unfold fan
  nlinarith

theorem mmSize {A C : Mat w X} {k : ℕ} (ok : 1 ≤ k) (hA : MB A k) (hC : MB C k) :
    MB (mm A C) (fan w * k) := fun i j => dotSize ok (hA i) (fun l => hC l j)

theorem mvSize {A : Mat w X} {z : Row w X} {k : ℕ} (ok : 1 ≤ k) (hA : MB A k) (hz : RB z k) :
    RB (mv A z) (fan w * k) := fun i => dotSize ok (hA i) hz

/-- Balanced transfer on the padded interval [i,i+2^t). -/
def prod (A : ℕ → Mat w X) : ℕ → ℕ → Mat w X
 | 0,i => A i
 | t+1,i => mm (prod A t i) (prod A t (i+2^t))

theorem prodSize {t i k : ℕ} {A : ℕ → Mat w X} (ok : 1 ≤ k)
    (hA : ∀ j, i ≤ j → j < i+2^t → MB (A j) k) : MB (prod A t i) ((fan w)^t*k) := by
  induction t generalizing i with
  | zero => rw [prod,pow_zero,one_mul]; exact hA i le_rfl (by simp)
  | succ t ih =>
    rw [prod,pow_succ',mul_assoc]
    rw [pow_succ] at hA
    have hh : 1 ≤ fan w ^ t * k := Nat.mul_pos (pow_pos (fanPos w) _) ok
    exact mmSize hh (ih (fun j hj hj' => hA j hj (by omega)))
      (ih (fun j hj hj' => hA j (by omega) (by omega)))

theorem lowExp (w : ℕ) : fan w ≤ 2^(fan w) := Nat.lt_two_pow_self.le

theorem powerLimit {t : ℕ} (ht : 2^t ≤ S) : fan w ^ t ≤ S^(fan w) := by
  apply le_trans (Nat.pow_le_pow_left (lowExp w) t)
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ht _

/-- `y` is the incoming name at the left endpoint. Its proof can be
    prolonged by ONE associativity step at each left turn, not unrolled
    along the chain. An internal seam gets the balanced right product. -/
theorem scan {t i k q L U : ℕ} {A : ℕ → Mat w X} {z y : Row w X} {H : F w X}
    (kpos : 1 ≤ k) (kp : fan w ^ t * k ≤ L) (cap : fan w ^ t * L ≤ U)
    (budget : fan w * (fan w * U) ≤ B)
    (hA : ∀ j, i ≤ j → j < i+2^t → MB (A j) k) (hz : RB z L) (hy : RB y U)
    (entry : ∀ j, Pr d B H ∅ q (y j) (mv (prod A t i) z j)) :
    ∃ f : ℕ → Row w X, f i = y ∧ f (i+2^t) = z ∧ (∀ j, RB (f j) U) ∧
      ∀ j, i ≤ j → j < i+2^t → ∀ l,
        Pr d B H ∅ (q+2*t) (f j l) (mv (A j) (f (j+1)) l) := by
  induction t generalizing i q L y z with
  | zero =>
    rw [pow_zero,one_mul] at cap
    refine ⟨fun j => if j = i then y else z, if_pos rfl, ?_, ?_, ?_⟩
    · simp
    · intro j; dsimp only; split; exact hy; exact rbMono hz cap
    · intro j hj hj' l
      rw [pow_zero] at hj'
      have : j = i := by omega
      subst j
      simpa [prod] using entry l
  | succ t ih =>
    have cpos := fanPos w
    have slack : L ≤ fan w*L := stretch w L
    have lt : fan w^t*k ≤ L := by
      rw [pow_succ',mul_assoc] at kp; exact (stretch w _).trans kp
    have cap' : fan w ^ t * (fan w * L) ≤ U := by
      rw [← mul_assoc,← pow_succ]; exact cap
    have lu : fan w * L ≤ U := (Nat.le_mul_of_pos_left _ (pow_pos cpos t)).trans cap'
    have lpos : 1 ≤ L := (show 1 ≤ fan w^t*k from Nat.mul_pos (pow_pos cpos t) kpos).trans lt
    have upos : 1 ≤ U := lpos.trans (slack.trans lu)
    let m := i+2^t
    let P := prod A t i
    let Q := prod A t m
    let b := mv Q z
    rw [pow_succ] at hA ⊢
    have al : ∀ j, i ≤ j → j < i+2^t → MB (A j) k :=
      fun j h h' => hA j h (by omega)
    have ar : ∀ j, m ≤ j → j < m+2^t → MB (A j) k :=
      fun j h h' => hA j (by unfold m at *;omega) (by unfold m at *;omega)
    have pl : MB P L := mbMono (prodSize kpos al) lt
    have qr : MB Q L := mbMono (prodSize kpos ar) lt
    have bb : RB b (fan w*L) := mvSize lpos qr hz
    have left : ∀ j, Pr d B H ∅ (q+2) (y j) (mv P b j) := by
      intro j
      have pu := mbMono pl (slack.trans lu)
      have qu := mbMono qr (slack.trans lu)
      have zu := rbMono hz (slack.trans lu)
      have c := stretch w U
      have h1 := mvSize (upos.trans c) (mmSize upos pu qu) (rbMono zu c)
      have h2 := mvSize (upos.trans c) (mbMono pu c) (mvSize upos qu zu)
      exact .trans (entry j) (.assoc P Q z j ((h1 j).trans budget) ((h2 j).trans budget))
    have right : ∀ j, Pr d B H ∅ 1 (b j) (mv Q z j) := by
      intro j
      exact .refl ((bb j).trans (lu.trans ((stretch w U).trans ((stretch w _).trans budget))))
    obtain ⟨f,fy,fm,fs,ff⟩ := ih (lt.trans slack) cap' al bb hy left
    obtain ⟨g,gm,gz,gs,gg⟩ := ih (lt.trans slack) cap' ar (rbMono hz slack) (rbMono bb lu) right
    have powp : 0 < 2^t := by positivity
    have meq : m = i+2^t := rfl
    refine ⟨fun j => if j < m then f j else g j, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [if_pos (by omega),fy]
    · dsimp only; rw [if_neg (by omega),show i+2^t*2=m+2^t by omega,gz]
    · intro j; dsimp only; split;exact fs j;exact gs j
    · intro j h h' l
      dsimp only
      by_cases hj : j < m
      · have link : (if j+1 < m then f (j+1) else g (j+1)) = f (j+1) := by
          split
          · rfl
          · rw [show j+1 = m by omega,gm]; exact fm.symm
        rw [if_pos hj,link]
        exact .pad (by omega) (ff j h hj l)
      · rw [if_neg hj,if_neg (show ¬j+1 < m by omega)]
        exact .pad (by omega) (gg j (by omega) (by omega) l)

end transfer

def labels (p : Network n e w) (s : Fin e → V n) (i : ℕ) : Mat w (Fin n) :=
  fun j k => (p.a i j k).bind (assign w s)

def tailRow (p : Network n e w) (s : Fin e → V n) : Row w (Fin n) :=
  fun j => (p.z j).bind (assign w s)

theorem polyRows {p : Network n e w} {t : Tests n} (hs : Small p t S)
    (s : Fin e → V n) (H : F w (Fin n)) :
    ∃ f : ℕ → Row w (Fin n), f (2^p.height) = tailRow p s ∧
      (∀ i, RB (f i) (room w S)) ∧ ∀ i, i < 2^p.height → ∀ j,
        Pr d (box w S) H ∅ (fuel S) (f i j) (mv (labels p s i) (f (i+1)) j) := by
  obtain ⟨pos,hn,_,_,len,ha,hz⟩ := hs
  have c := fanPos w
  have hA : ∀ i, 0 ≤ i → i < 0+2^p.height → MB (labels p s i) (useSize S) := by
    intro i _ hi j k
    exact (subst_size _ (by omega) (assignSize hn s)).trans
      (Nat.mul_le_mul_right _ (ha i (by omega) j k))
  have hZ : RB (tailRow p s) (useSize S) := fun j =>
    (subst_size _ (by omega) (assignSize hn s)).trans (Nat.mul_le_mul_right _ (hz j))
  have u1 : 1 ≤ useSize S := Nat.mul_pos pos (by omega)
  have u2 : useSize S ≤ chunk w S := Nat.le_mul_of_pos_left _ (pow_pos pos _)
  have hC := u1.trans u2
  have hh := powerLimit (w:=w) len
  have kp : fan w ^ p.height * useSize S ≤ chunk w S := Nat.mul_le_mul_right _ hh
  have cp : fan w ^ p.height * chunk w S ≤ room w S :=
    Nat.mul_le_mul_right _ (hh.trans (Nat.pow_le_pow_left (by omega) _))
  have cb : fan w * chunk w S ≤ room w S := by
    exact Nat.mul_le_mul_right _ ((lowExp w).trans (Nat.pow_le_pow_left (show 2 ≤ S+1 by omega) _))
  have cut : fan w * (fan w * room w S) ≤ box w S := by unfold box;omega
  have rB := ((stretch w (room w S)).trans ((stretch w _).trans cut))
  have hp := mbMono (prodSize u1 hA) kp
  have hy := rbMono (mvSize hC hp (rbMono hZ u2)) cb
  have first : ∀ j, Pr d (box w S) H ∅ 1 (mv (prod (labels p s) p.height 0) (tailRow p s) j) (mv (prod (labels p s) p.height 0) (tailRow p s) j) := fun j =>
    Pr.refl ((hy j).trans rB)
  obtain ⟨f,_,hz',b',q⟩ := scan u1 kp cp cut hA (rbMono hZ u2) hy first
  rw [zero_add] at hz' q
  refine ⟨f,hz',b',fun i hi j => .pad ?_ (q i (Nat.zero_le _) hi j)⟩
  have : p.height < 2^p.height := Nat.lt_two_pow_self
  unfold fuel;nlinarith

def replace (s : Fin e → V n) (f : ℕ → Row w (Fin n)) : Name n e w → F w (Fin n) :=
  Sum.elim (assign w s) (fun a => f a.1 a.2)

theorem shift (s : Fin e → V n) (f : ℕ → Row w (Fin n)) (a : F w (Base n e)) :
    (bring a).bind (replace s f) = a.bind (assign w s) := by
  rw [bring,subst_subst];rfl

theorem compatible {p : Network n e w} {t : Tests n} {l : List (V n)}
    {f : F w (Fin n)} {N : ℕ} (hs : Small p t S) (hl : l.length ≤ S)
    (ok : ∃ ψ, AtZero l ψ) {s : Fin e → V n} (hg : ∀ i, Local l s (s i) (p.g i))
    (raw : Raw d S (BookOf p) N (orig e f) (bit 1)) :
    Pr d (box w S) (guard w l) ∅ (N*fuel S) f (bit 1) := by
  obtain ⟨v,vt,vb,step⟩ := polyRows (d:=d) hs s (guard w l)
  have pos := hs.1
  have hn := hs.2.1
  have u2 : 2*S+1 ≤ useSize S := Nat.le_mul_of_pos_left _ pos
  have u3 : useSize S ≤ chunk w S := Nat.le_mul_of_pos_left _ (pow_pos pos _)
  have u4 : chunk w S ≤ room w S := Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos S) _)
  have small := u2.trans (u3.trans u4)
  have bound : ∀ i, (replace s v i).sz ≤ room w S := by
    rintro (i|⟨i,j⟩)
    · exact (assignSize hn _ _).trans small
    · exact vb i j
  have hb := roomSmall (w:=w) hn
  have hl1 : 1 ≤ fuel S := by unfold fuel;nlinarith
  have sup : ∀ a b, (a,b) ∈ BookOf p → Pr d (box w S) (guard w l) ∅ (fuel S)
      (a.bind (replace s v)) (b.bind (replace s v)) := by
    intro a b hyp
    rcases hyp with ⟨j,eq⟩ | ⟨i,j,hi,eq⟩ | ⟨j,eq⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [shift];exact gateLine hn hl ok (hg j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp only [F.bind,shift];exact step i hi j
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [shift]
      have bb : room w S ≤ box w S := by
        have h := (stretch w (room w S)).trans (stretch w _); unfold box;omega
      change Pr _ _ _ _ _ (v (2^p.height) j) (tailRow p s j)
      rw [← vt];exact .pad hl1 (.refl ((vb _ j).trans bb))
  have big : S*room w S ≤ box w S := by
    unfold box;omega
  have r := replay (by omega) hl1 (by omega) big bound raw sup
  rw [orig,subst_subst] at r
  change Pr _ _ _ _ _ (f.bind var) (bit 1) at r
  rwa [subst_self] at r

theorem visit {p : Network n e w} {t : Tests n} {l : List (V n)}
    {f : F w (Fin n)} {N : ℕ} (hs : Small p t S) (hf : f.sz ≤ S) (hn : N ≤ S)
    (raw : Raw d S (BookOf p) N (orig e f) (bit 1))
    (q : Tests n) (depth : l.length+q.depth ≤ S) (good : Good p.g l q) :
    Pr d (box w S) (guard w l) ∅ (q.leaves * bill S - (4*S+4)) f (bit 1) := by
  have nv := hs.2.1
  have small := roomSmall (w:=w) (le_refl S)
  induction q generalizing l with
  | leaf =>
    have hl : l.length ≤ S := by omega
    rw [Tests.leaves,one_mul]
    by_cases ok : ∃ ψ, AtZero l ψ
    · obtain ⟨s,hg⟩ := good ok
      have hle := Nat.mul_le_mul_right (fuel S) hn
      exact .pad (by unfold bill;rw [add_mul];omega) (compatible hs hl ok hg raw)
    · have p0 : Pr d (box w S) (guard w l) ∅ (charge n l.length) (rep w (u n)) (bit 0) :=
        proveRow nv hl (noBranch ok)
      have hp : Pr d (box w S) (guard w l) ∅ (n+1) (rep w (u n)) (bit 1) := toBit nv 1
      have := buffer nv hl
      exact .pad (by unfold bill;rw [add_mul];omega)
        (.absurd (by omega) (by change 1 ≤ _;omega) (.trans (.sym hp) p0))
  | node a left right ih jh =>
    rw [Tests.depth] at depth
    rw [Good] at good
    have p0 := ih (l:=a::l) (by simp only [List.length_cons];omega) good.1
    have p1 := jh (l:=(a+u n)::l) (by simp only [List.length_cons];omega) good.2
    have flip : Pr d (box w S) (guard w l) ∅ (2*n+1+(n+1)+1)
        (add (rep w a) (bit 1)) (rep w (a+u n)) :=
      .toggle (by rw [F.sz,rlen];change 1 + (2*n+1) + 1 ≤ _;omega)
        (norm nv a (u n)) (toBit nv 1)
    have leaves : ∀ a : Tests n, 1 ≤ a.leaves := by
      intro b;induction b with
      | leaf => exact le_rfl
      | node _ _ _ u v => rw [Tests.leaves]; omega
    have a1 := Nat.le_mul_of_pos_left (bill S) (leaves left)
    have b1 := Nat.le_mul_of_pos_left (bill S) (leaves right)
    have q1 : 4*S+4 ≤ bill S := by unfold bill;omega
    rw [Tests.leaves,add_mul]
    exact .pad (by omega) (.split (guardSmall nv (a::l) (by simp only [List.length_cons];omega))
      (guardSmall nv ((a+u n)::l) (by simp only [List.length_cons];omega)) flip p0 p1)

end AffinePaths

theorem solution : AffinePaths.Legitimate ∧ AffinePaths.Simulation := by
  refine ⟨?_,?_⟩
  · intro w d B n h a b G N p
    exact ⟨sound p,sizes p⟩
  intro n e w d S p t f N hs hf hn good proof
  exact .pad (Nat.sub_le ..) (visit hs hf hn proof t (l:=[]) (by simpa using hs.2.2.2.1) good)
