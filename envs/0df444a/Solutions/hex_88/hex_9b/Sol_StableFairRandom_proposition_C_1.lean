-- Prove2me | solution 1 for StableFairRandom.proposition_C_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:50.956726+00:00
-- url     : https://prove2.me/submissions/bb592e34-0f31-42e7-adef-5ea2bea15abf

import Definitions.hex_25.hex_b3.Def_DiscreteConvex_MConvexSetsB_IntEmbed
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0b.hex_15.Def_ConstrainedTrading_MNatConvexSet
import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_fa.hex_07.Def_StableFairRandom_Rationalization
open StableFairRandom ConstrainedTrading Matrix
private theorem contact {E T : Type*} [Fintype E] [Fintype T]
    (z : T → E → ℝ) (u : T → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (Set.range z)) :
    ∃ (a : ℝ) (p : E → ℝ), (∀ t, u t ≤ a + p ⬝ᵥ z t) ∧
      x ∈ convexHull ℝ (z '' {t | u t = a + p ⬝ᵥ z t}) := by
  classical
  let A : Matrix T (Option E) ℝ := fun t => Option.elim' 1 (z t)
  let c : Option E → ℝ := Option.elim' 1 x
  obtain ⟨K, hK⟩ := (Set.finite_range u).bddAbove
  have hp : ∃ s, A *ᵥ s ≤ -u := by
    refine ⟨Pi.single none (-K), fun t => ?_⟩
    change (A t) ⬝ᵥ Pi.single none (-K) ≤ -u t
    simpa [dotProduct, A, Pi.single_apply] using neg_le_neg (hK (Set.mem_range_self t))
  have hd : ∃ l, 0 ≤ l ∧ Aᵀ *ᵥ l = c := by
    obtain ⟨ι, _, w, v, hw, h1, hv, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose t ht using hv
    let l := fun j => ∑ i, if t i = j then w i else 0
    refine ⟨l, fun j => Finset.sum_nonneg fun i _ => by split <;> simp_all, ?_⟩
    funext e
    change ∑ j, A j e * l j = c e
    simp only [l, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    cases e with
    | none => simpa [A, c, Option.elim'] using h1
    | some e =>
      have hh := congrFun hsum e
      simpa [A, c, Option.elim', ht, Finset.sum_apply, mul_comm] using hh
  obtain ⟨s, l, hs, hl, hm, heq, _⟩ := LP.strong_duality_matrix A (-u) c hp hd
  have H (t : T) : u t ≤ -s none + (fun e => -s (some e)) ⬝ᵥ z t := by
    have h := hs t
    change ∑ b, A t b * s b ≤ -u t at h
    rw [Fintype.sum_option] at h
    simp only [A, Option.elim', one_mul] at h
    change u t ≤ -s none + ∑ e, -s (some e) * z t e
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [show (∑ e, s (some e) * z t e) = ∑ e, z t e * s (some e) by simp [mul_comm]]
    linarith
  have row (e : Option E) : ∑ t, A t e * l t = c e := congrFun hm e
  have h1 : ∑ t, l t = 1 := by simpa [A, c, Option.elim'] using row none
  have hmean (e : E) : ∑ t, l t * z t e = x e := by
    simpa [A, c, Option.elim', mul_comm] using row (some e)
  have slack (t : T) : 0 ≤ l t * ((-u) t - (A *ᵥ s) t) :=
    mul_nonneg (hl t) (sub_nonneg.mpr (hs t))
  have zero : ∑ t, l t * ((-u) t - (A *ᵥ s) t) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    change l ⬝ᵥ (-u) - l ⬝ᵥ (A *ᵥ s) = 0
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hm, heq, dotProduct_comm l]
    exact sub_self _
  let S := Finset.univ.filter (fun t => l t ≠ 0)
  refine ⟨-s none, fun e => -s (some e), H, ?_⟩
  have hxsum : ∑ t ∈ S, l t • z t = x := by
    ext e
    rw [← hmean]
    simp only [S, Finset.sum_filter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_apply, Pi.zero_apply]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [← hxsum]
  apply (convex_convexHull ℝ _).sum_mem (t := S) (fun t _ => hl t)
  · rw [← h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).2
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => slack t)).mp zero t (Finset.mem_univ t)
    have hh := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ht')
    apply subset_convexHull ℝ _
    refine ⟨t, ?_, rfl⟩
    change -u t = ∑ b, A t b * s b at hh
    rw [Fintype.sum_option] at hh
    simp only [A, Option.elim', one_mul] at hh
    change u t = -s none + ∑ e, -s (some e) * z t e
    simp only [neg_mul, Finset.sum_neg_distrib]
    rw [show (∑ e, s (some e) * z t e) = ∑ e, z t e * s (some e) by simp [mul_comm]]
    linarith
private theorem hull_lottery {E T : Type*} (B : Set T) (z : T → E → ℝ) (x : E → ℝ)
    (hx : x ∈ convexHull ℝ (z '' B)) :
    ∃ μ : T →₀ ℝ, IsDistribution μ ∧ (∀ t ∈ μ.support, t ∈ B) ∧
      ∀ e, μ.sum (fun t l => l * z t e) = x e := by
  classical
  obtain ⟨ι, _, w, v, hw, h1, hv, heq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose t ht htv using hv
  let weights := Finsupp.equivFunOnFinite.symm w
  let μ := weights.mapDomain t
  have eval (i : ι) : weights i = w i := rfl
  have sum_eq (f : T → ℝ) : μ.sum (fun t l => l * f t) = ∑ i, w i * f (t i) := by
    change (weights.mapDomain t).sum _ = _
    rw [Finsupp.sum_mapDomain_index (h := fun t l => l * f t) (by simp) (by intros; apply add_mul)]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    rfl
  refine ⟨μ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s
    by_cases h : s ∈ μ.support
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
      exact (Finsupp.mapDomain_apply_eq_sum t weights).symm ▸ Finset.sum_nonneg (fun i _ => hw i)
    · exact le_of_eq (Finsupp.notMem_support_iff.mp h).symm
  · simpa using (sum_eq (fun _ => 1)).trans (by simpa using h1)
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hs)
    exact ht i
  · intro e
    rw [sum_eq]
    simpa [htv, Finset.sum_apply] using congrFun heq e
private theorem realval (v : WithBot ℝ) (h : v ≠ ⊥) :
    wbToEReal v = ((v.unbotD 0 : ℝ) : EReal) := by
  lift v to ℝ using h
  rfl

private theorem expected {T : Type*} (w : T →₀ ℝ) (g : T → WithBot ℝ)
    (h : ∀ t ∈ w.support, g t ≠ ⊥) :
    lotteryValue g w = ((w.sum fun t l => l * (g t).unbotD 0 : ℝ) : EReal) := by
  classical
  unfold lotteryValue Finsupp.sum
  have castsum (S : Finset T) (f : T → ℝ) :
      ((∑ t ∈ S, f t : ℝ) : EReal) = ∑ t ∈ S, (f t : EReal) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [ha, EReal.coe_add, ih]
  rw [castsum]
  apply Finset.sum_congr rfl
  intro t ht
  simp only
  rw [realval _ (h t ht), EReal.coe_mul]

private theorem expected_le {T E : Type*} (w : T →₀ ℝ) (hw : IsDistribution w)
    (p : T → E → ℤ) (g : (E → ℤ) → WithBot ℝ)
    (hd : ∀ t ∈ w.support, g (p t) ≠ ⊥) :
    ((w.sum fun t l => l * (g (p t)).unbotD 0 : ℝ) : EReal) ≤
      concaveExt g (fun e => w.sum fun t l => l * (p t e : ℝ)) := by
  classical
  let μ := w.mapDomain p
  have sum_eq (f : (E → ℤ) → ℝ) :
      (μ.sum fun z l => l * f z) = w.sum fun t l => l * f (p t) :=
    Finsupp.sum_mapDomain_index (by simp) (by intros; apply add_mul)
  have pos (z) (hz : z ∈ μ.support) : 0 < μ z := by
    apply lt_of_le_of_ne _ (Ne.symm (Finsupp.mem_support_iff.mp hz))
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    dsimp [μ]
    rw [Finsupp.mapDomain_apply_eq_sum]
    exact Finset.sum_nonneg fun t _ => hw.1 t
  have hgd (z) (hz : z ∈ μ.support) : g z ≠ ⊥ := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    exact hd t ht
  apply le_sSup
  refine ⟨μ.support, μ, ⟨pos, ?_, fun e => sum_eq _⟩, ?_⟩
  · exact (by simpa [Finsupp.sum] using (sum_eq (fun _ => 1)) : _ = ∑ t ∈ w.support, w t).trans hw.2
  · rw [← sum_eq (fun z => (g z).unbotD 0), ← expected μ g hgd]
    rfl

open DiscreteConvex.MConvexSetsB
private theorem convexrep_mem {E : Type*} (x : E → ℝ) (S : Finset (E → ℤ))
    (w : (E → ℤ) → ℝ) (hr : IsConvexRep x S w) (B : Set (E → ℤ)) (hb : ↑S ⊆ B) :
    x ∈ convexHull ℝ (IntEmbed B) := by
  have hsum : ∑ t ∈ S, w t • intToReal t = x := by
    ext e
    simpa [Finset.sum_apply, intToReal] using hr.2.2 e
  rw [← hsum]
  exact (convex_convexHull ℝ _).sum_mem (fun t ht => (hr.1 t ht).le) hr.2.1
    (fun t ht => subset_convexHull ℝ _ ⟨t, hb ht, rfl⟩)

private theorem badrep {E : Type*} (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ)
    (S : Finset (E → ℤ)) (w) (hr : IsConvexRep x S w) (z) (hz : z ∈ S) (hg : g z = ⊥) :
    repValue g S w = ⊥ := by
  classical
  unfold repValue
  rw [← Finset.add_sum_erase _ _ hz, hg]
  simp [WithBot.recBotCoe, EReal.coe_mul_bot_of_pos (hr.1 z hz)]

private theorem mem_dom_hull {E : Type*} (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ)
    (hx : concaveExt g x ≠ ⊥) : x ∈ convDom g := by
  classical
  by_contra h
  apply hx
  apply le_antisymm _ bot_le
  apply sSup_le
  rintro _ ⟨S, w, hr, rfl⟩
  by_cases hd : ∀ t ∈ S, g t ≠ ⊥
  · exact (h (convexrep_mem x S w hr _ hd)).elim
  · push Not at hd
    obtain ⟨t, ht, hgt⟩ := hd
    exact (badrep g x S w hr t ht hgt).le

private theorem sum_affine {E T : Type*} [Fintype E] (S : Finset T) (w : T → ℝ)
    (z : T → E → ℝ) (a : ℝ) (p x : E → ℝ) (h1 : ∑ t ∈ S, w t = 1)
    (hm : ∀ e, ∑ t ∈ S, w t * z t e = x e) :
    ∑ t ∈ S, w t * (a + p ⬝ᵥ z t) = a + p ⬝ᵥ x := by
  simp only [dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← hm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

private theorem affine_upper {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p : E → ℝ) (h : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) (x : E → ℝ) :
    concaveExt g x ≤ ((a + p ⬝ᵥ x : ℝ) : EReal) := by
  classical
  apply sSup_le
  rintro _ ⟨S, w, hr, rfl⟩
  by_cases hd : ∀ t ∈ S, g t ≠ ⊥
  · let μ := Finsupp.onFinset S (fun t => if t ∈ S then w t else 0) (by aesop)
    have hS : μ.support = S := by
      ext t
      simp only [Finsupp.mem_support_iff]
      by_cases ht : t ∈ S <;> simp [μ, ht, (fun h : t ∈ S => (hr.1 t h).ne')]
    have hw (t) (ht : t ∈ S) : μ t = w t := by simp [μ, ht]
    have hu : lotteryValue g μ = repValue g S w := by
      unfold lotteryValue repValue Finsupp.sum
      rw [hS]
      exact Finset.sum_congr rfl fun t ht => by simp only [hw t ht, wbToEReal]
    rw [← hu, expected μ g (hS ▸ hd), EReal.coe_le_coe_iff]
    unfold Finsupp.sum
    rw [hS, ← sum_affine S w intToReal a p x hr.2.1 hr.2.2]
    apply Finset.sum_le_sum
    intro t ht
    rw [hw t ht]
    exact mul_le_mul_of_nonneg_left ((WithBot.unbotD_le_iff (fun h => ((hd t ht) h).elim)).2 (h t)) (hr.1 t ht).le
  · push Not at hd
    obtain ⟨t, ht, hgt⟩ := hd
    rw [badrep g x S w hr t ht hgt]
    exact bot_le

private theorem exists_contact {E : Type*} [Fintype E] (q : ℕ) (g : (E → ℤ) → WithBot ℝ)
    (hb : DomInBox q g) (x : E → ℝ) (hx : x ∈ convDom g) :
    ∃ (a : ℝ) (p : E → ℝ), (∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) ∧
      x ∈ convexHull ℝ (IntEmbed {t | g t = ↑(a + p ⬝ᵥ intToReal t)}) := by
  classical
  let D := {t : E → ℤ | g t ≠ ⊥}
  have hfin : D.Finite := (Set.finite_Icc (0 : E → ℤ) (fun _ => (q : ℤ))).subset
    fun t ht => ⟨fun e => (hb t ht e).1, fun e => (hb t ht e).2⟩
  letI := hfin.fintype
  have he : Set.range (fun t : D => intToReal t.1) = intToReal '' D := by ext z; simp [Set.mem_range, Set.mem_image]
  obtain ⟨a, p, hu, hc⟩ := contact (fun t : D => intToReal t.1)
    (fun t => (g t.1).unbotD 0) x (he ▸ hx)
  refine ⟨a, p, ?_, convexHull_mono ?_ hc⟩
  · intro t
    by_cases ht : g t = ⊥
    · simp [ht]
    · obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp ht
      have H := hu ⟨t, ht⟩
      simp only [← hv, WithBot.unbotD_coe] at H
      rw [← hv]
      exact WithBot.coe_le_coe.mpr H
  · rintro _ ⟨⟨t, ht⟩, ht', rfl⟩
    refine ⟨t, ?_, rfl⟩
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp ht
    change (g t).unbotD 0 = a + p ⬝ᵥ intToReal t at ht'
    change g t = ↑(a + p ⬝ᵥ intToReal t)
    rw [← ht', ← hv]
    rfl

private theorem contact_exchange {E : Type*} [Fintype E] [DecidableEq E]
    (g : (E → ℤ) → WithBot ℝ) (hg : MNatConcave g) (a : ℝ) (p : E → ℝ)
    (h : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t)) :
    MNatConvexSet {t | g t = ↑(a + p ⬝ᵥ intToReal t)} := by
  intro x hx y hy u hu
  let L (t : E → ℤ) := a + p ⬝ᵥ intToReal t
  change g x = ↑(L x) at hx
  change g y = ↑(L y) at hy
  have transfer (v w : E → ℤ) (hs : ∀ e, x e + y e = v e + w e)
      (he : g x + g y ≤ g v + g w) : g v = ↑(L v) ∧ g w = ↑(L w) := by
    rw [hx, hy, ← WithBot.coe_add] at he
    have hv : g v ≠ ⊥ := by intro hv; simp [hv] at he
    have hw : g w ≠ ⊥ := by intro hw; simp [hw] at he
    obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.mp hv
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hw
    rw [← hc, ← hd, ← WithBot.coe_add, WithBot.coe_le_coe] at he
    have H (e) : intToReal x e + intToReal y e = intToReal v e + intToReal w e := by
      unfold intToReal
      exact_mod_cast hs e
    have hl : L x + L y = L v + L w := by
      dsimp [L]
      have eq : intToReal x + intToReal y = intToReal v + intToReal w := funext H
      have := congrArg (p ⬝ᵥ ·) eq
      rw [dotProduct_add, dotProduct_add] at this
      linarith
    have hc' : c ≤ L v := WithBot.coe_le_coe.mp (hc ▸ h v)
    have hd' : d ≤ L w := WithBot.coe_le_coe.mp (hd ▸ h w)
    rw [← hc, ← hd]
    exact ⟨congrArg _ (show c = L v by linarith), congrArg _ (show d = L w by linarith)⟩
  rcases hg x y (hx ▸ WithBot.coe_ne_bot) (hy ▸ WithBot.coe_ne_bot) u hu with hm | ⟨v, hv, hm⟩
  · left
    exact transfer _ _ (fun e => by ring) hm
  · exact Or.inr ⟨v, hv, transfer _ _ (fun e => by ring) hm⟩

private theorem contact_value {E T : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hu : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (μ : T →₀ ℝ) (hμ : IsDistribution μ) (z : T → E → ℤ)
    (hm : ∀ e, μ.sum (fun t l => l * (z t e : ℝ)) = x e)
    (ht : ∀ t ∈ μ.support, g (z t) = ↑(a + p ⬝ᵥ intToReal (z t))) :
    lotteryValue (fun t => g (z t)) μ = concaveExt g x := by
  have hd (t) (h : t ∈ μ.support) : g (z t) ≠ ⊥ := ht t h ▸ WithBot.coe_ne_bot
  rw [expected μ _ hd]
  have hobj : μ.sum (fun t l => l * (g (z t)).unbotD 0) = a + p ⬝ᵥ x := by
    rw [← sum_affine μ.support μ (fun t => intToReal (z t)) a p x hμ.2 hm]
    exact Finset.sum_congr rfl fun t h => by simp only [ht t h, WithBot.unbotD_coe]
  refine le_antisymm ?_ ?_
  · have H := expected_le μ hμ z g hd
    have eq : (fun e => μ.sum fun t l => l * (z t e : ℝ)) = x := funext hm
    rwa [eq] at H
  · rw [hobj]
    exact affine_upper g a p hu x
private theorem finite_lower {E T : Type*} [Fintype T] (g : (E → ℤ) → WithBot ℝ)
    (t : T → E → ℤ) (w : T → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hd : ∀ i, g (t i) ≠ ⊥) :
    ((∑ i, w i * (g (t i)).unbotD 0 : ℝ) : EReal) ≤
      concaveExt g (fun e => ∑ i, w i * (t i e : ℝ)) := by
  classical
  let μ := Finsupp.equivFunOnFinite.symm w
  have hs (f : T → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) : μ.sum f = ∑ i, f i (w i) := by
    rw [Finsupp.sum_fintype _ _ hf]
    rfl
  have d : IsDistribution μ := ⟨hw,by rwa [hs _ (by simp)]⟩
  have H := expected_le μ d t g (fun i _ => hd i)
  have sm (f : T → ℝ) := hs (fun i r => r * f i) (by simp)
  simpa only [sm] using H

open DiscreteConvex.MConvexSetsB
private def mask (w : Fin 3 → Bool) (i : Fin 3) : ℤ := if w i then 1 else 0
private def binary (t : Fin 3 → ℤ) := ∀ i, 0 ≤ t i ∧ t i ≤ 1
private instance (t : Fin 3 → ℤ) : Decidable (binary t) := by unfold binary; infer_instance
private def tab (bonus : Bool) (t : Fin 3 → ℤ) : WithBot ℤ :=
  if binary t then ↑(4*t 0 + 2*t 1 + t 2 - 8*max (t 0+t 1+t 2-2) 0 +
    (if bonus && decide (t 0 = 1 ∧ t 1 = 1 ∧ t 2 = 0) then 97 else 0)) else ⊥
private def realTab (bonus : Bool) (t : Fin 3 → ℤ) : WithBot ℝ :=
  (tab bonus t).map (Int.cast : ℤ → ℝ)
private theorem mask_exists (t : Fin 3 → ℤ) (h : binary t) : ∃ w, mask w = t := by
  refine ⟨fun i => decide (t i = 1),funext fun i => ?_⟩
  have H := h i
  by_cases hi : t i = 1 <;> simp [mask,hi] <;> omega
private theorem tab_le (s t : WithBot ℤ) :
    s.map (Int.cast : ℤ → ℝ) ≤ t.map (Int.cast : ℤ → ℝ) ↔ s ≤ t := by
  induction s using WithBot.recBotCoe <;> induction t using WithBot.recBotCoe <;> simp
private theorem tab_add (s t : WithBot ℤ) :
    (s+t).map (Int.cast : ℤ → ℝ) = s.map (Int.cast : ℤ → ℝ) + t.map (Int.cast : ℤ → ℝ) := by
  induction s using WithBot.recBotCoe <;> induction t using WithBot.recBotCoe <;> simp [←WithBot.coe_add]
private theorem tab_norm (b : Bool) : IsNormalizedOnSubsets (realTab b) := by
  constructor
  · intro s
    change _ ↔ binary s
    by_cases h : binary s <;> simp [realTab,tab,h]
  · have he : binary 0 := by intro i; simp
    simp [realTab,tab,he]
private theorem tab_order :
    ∀ s t : Fin 3 → Bool, tab false (mask s) ≤ tab false (mask t) ↔ tab true (mask s) ≤ tab true (mask t) := by
  decide
private theorem tab_ex_int :
    ∀ s t : Fin 3 → Bool, ∀ i : Fin 3, mask t i < mask s i →
    tab false (mask s) + tab false (mask t) ≤
      tab false (fun k => mask s k - CharVec i k) + tab false (fun k => mask t k + CharVec i k) ∨
    ∃ j : Fin 3, mask s j < mask t j ∧
      tab false (mask s) + tab false (mask t) ≤
        tab false (fun k => mask s k - CharVec i k + CharVec j k) +
        tab false (fun k => mask t k + CharVec i k - CharVec j k) := by
  decide
private theorem tab_mnat : MNatConcave (realTab false) := by
  intro x y hx hy i hi
  obtain ⟨s,rfl⟩ := mask_exists x ((tab_norm false).1 x |>.mp hx)
  obtain ⟨t,rfl⟩ := mask_exists y ((tab_norm false).1 y |>.mp hy)
  rcases tab_ex_int s t i hi with h|⟨j,hj,h⟩
  · left; simpa only [realTab,← tab_add,tab_le] using h
  · right; refine ⟨j,hj,?_⟩; simpa only [realTab,← tab_add,tab_le] using h
private theorem int_bound (b : Bool) (t : Fin 3 → ℤ) (r : ℤ) (h : tab b t ≤ (r : WithBot ℤ)) :
    realTab b t ≤ ((r : ℝ) : WithBot ℝ) := (tab_le _ _).mpr h
private theorem v_bound (x : Fin 3 → ℝ) : concaveExt (realTab false) x ≤ ↑(4*x 0+2*x 1+x 2) := by
  let p : Fin 3 → ℝ := ![4,2,1]
  have H (s : Fin 3 → Bool) : tab false (mask s) ≤ ↑(4*mask s 0+2*mask s 1+mask s 2) := by
    have all : ∀ s : Fin 3 → Bool, tab false (mask s) ≤ ↑(4*mask s 0+2*mask s 1+mask s 2) := by decide
    exact all s
  have M (t) : realTab false t ≤ ↑((0 : ℝ)+p ⬝ᵥ intToReal t) := by
    by_cases ht : binary t
    · obtain ⟨s,rfl⟩ := mask_exists t ht
      have hh := int_bound _ _ _ (H s)
      simpa [realTab,p,dotProduct,Fin.sum_univ_three,intToReal] using hh
    · simp [realTab,tab,ht]
  simpa [p,dotProduct,Fin.sum_univ_three] using affine_upper (realTab false) 0 p M x
private theorem u_bound (x : Fin 3 → ℝ) : concaveExt (realTab true) x ≤ ↑(1+100*x 0+2*x 1) := by
  let p : Fin 3 → ℝ := ![100,2,0]
  have all : ∀ s : Fin 3 → Bool, tab true (mask s) ≤ ↑(1+100*mask s 0+2*mask s 1) := by decide
  have M (t) : realTab true t ≤ ↑((1 : ℝ)+p ⬝ᵥ intToReal t) := by
    by_cases ht : binary t
    · obtain ⟨s,rfl⟩ := mask_exists t ht
      have hh := int_bound _ _ _ (all s)
      simpa [realTab,p,dotProduct,Fin.sum_univ_three,intToReal,add_assoc] using hh
    · simp [realTab,tab,ht]
  simpa [p,dotProduct,Fin.sum_univ_three,add_assoc] using affine_upper (realTab true) 1 p M x

private noncomputable def cap3 : Fin 3 → ℝ := ![1/2,1/2,1]
private noncomputable def half3 : Fin 3 → ℝ := fun _ => 1/2
private theorem pair_lower (b : Bool) (s t : Fin 3 → ℤ) (u v : ℤ)
    (hs : tab b s = ↑u) (ht : tab b t = ↑v) :
    (((u+v : ℝ)/2 : ℝ) : EReal) ≤ concaveExt (realTab b) (fun i => ((s i : ℝ)+t i)/2) := by
  let P (k : Bool) := if k then s else t
  have hb (k) : realTab b (P k) ≠ ⊥ := by cases k <;> simp [realTab,P,hs,ht]
  have h := finite_lower (realTab b) P (fun _ => 1/2) (by intro; norm_num)
    (by norm_num [Fintype.sum_bool]) hb
  convert h using 1
  · congr 1
    simp [realTab,P,Fintype.sum_bool,hs,ht]
    ring
  · congr 1
    ext i
    simp [P,Fintype.sum_bool]
    ring
private theorem disagrees : fracChoice (realTab false) cap3 ≠ fracChoice (realTab true) cap3 := by
  have H := pair_lower false ![1,0,1] ![0,1,1] 5 3 (by decide) (by decide)
  have hu := pair_lower true ![1,1,0] ![0,0,1] 103 1 (by decide) (by decide)
  have E : (fun i => (((![1,0,1] : Fin 3 → ℤ) i : ℝ)+((![0,1,1] : Fin 3 → ℤ) i : ℝ))/2) = cap3 :=
    funext fun i => by fin_cases i <;> norm_num [cap3]
  have F : (fun i => (((![1,1,0] : Fin 3 → ℤ) i : ℝ)+((![0,0,1] : Fin 3 → ℤ) i : ℝ))/2) = half3 :=
    funext fun i => by fin_cases i <;> norm_num [half3]
  rw [E] at H
  rw [F] at hu
  have hc : 0 ≤ cap3 := fun i => by fin_cases i <;> norm_num [cap3]
  have h₁ : half3 ∈ fracChoice (realTab true) cap3 := by
    refine ⟨fun i => by norm_num [half3],fun i => by fin_cases i <;> norm_num [half3,cap3],?_⟩
    intro z hz hzc
    apply (u_bound z).trans (_root_.le_trans _ hu)
    apply EReal.coe_le_coe_iff.mpr
    have a := hzc 0
    have b := hzc 1
    norm_num [cap3] at a b ⊢
    linarith
  intro eq
  rw [← eq] at h₁
  have bad := H.trans ((h₁.2.2 cap3 hc le_rfl).trans (v_bound half3))
  norm_num [half3] at bad

theorem solution :
    ∃ (R : (Fin 3 → ℤ) → (Fin 3 → ℤ) → Prop) (v u : (Fin 3 → ℤ) → WithBot ℝ)
      (x : Fin 3 → ℝ),
      IsWeakOrderOnSubsets R ∧ IsRationalization R v ∧ MNatConcave v ∧
      IsRationalization R u ∧ ¬ MNatConcave u ∧
      (0 ≤ x ∧ x ≤ 1) ∧ fracChoice v x ≠ fracChoice u x := by
  let R (s t : Fin 3 → ℤ) := realTab false t ≤ realTab false s
  have rat : IsRationalization R (realTab true) := by
    refine ⟨tab_norm true,?_⟩
    intro s t hs ht
    obtain ⟨s,rfl⟩ := mask_exists s hs
    obtain ⟨t,rfl⟩ := mask_exists t ht
    exact (tab_le _ _).trans ((tab_order t s).trans (tab_le _ _).symm)
  refine ⟨R,realTab false,realTab true,cap3,⟨fun s t _ _ => le_total _ _,fun _ _ _ _ _ _ h h' => h'.trans h⟩,
    ⟨tab_norm false,fun _ _ _ _ => Iff.rfl⟩,tab_mnat,rat,?_,⟨?_,?_⟩,disagrees⟩
  · intro h
    have hh := h (![1,1,0] : Fin 3 → ℤ) ![0,0,1] (by apply ((tab_norm true).1 _).mpr; intro i; fin_cases i <;> decide)
      (by apply ((tab_norm true).1 _).mpr; intro i; fin_cases i <;> decide) 0 (show (0 : ℤ) < 1 by decide)
    have bad : ¬ (tab true ![1,1,0] + tab true ![0,0,1] ≤
      tab true (fun w => (![1,1,0] : Fin 3 → ℤ) w - CharVec 0 w) +
      tab true (fun w => (![0,0,1] : Fin 3 → ℤ) w + CharVec 0 w) ∨
      ∃ j : Fin 3, (![1,1,0] : Fin 3 → ℤ) j < ![0,0,1] j ∧
      tab true ![1,1,0] + tab true ![0,0,1] ≤
        tab true (fun w => (![1,1,0] : Fin 3 → ℤ) w - CharVec 0 w + CharVec j w) +
        tab true (fun w => (![0,0,1] : Fin 3 → ℤ) w + CharVec 0 w - CharVec j w)) := by decide
    apply bad
    simpa only [realTab,←tab_add,tab_le,SuppNeg,Set.mem_setOf_eq] using hh
  · intro i; fin_cases i <;> norm_num [cap3]
  · intro i; fin_cases i <;> norm_num [cap3]

