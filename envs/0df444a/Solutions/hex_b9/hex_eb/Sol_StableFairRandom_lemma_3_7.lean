-- Prove2me | solution 1 for StableFairRandom.lemma_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:32.317606+00:00
-- url     : https://prove2.me/submissions/442770d4-4160-4f88-adf4-46c3882b70f7

import Theorems.hex_e6.hex_bd.Thm_StableFairRandom_fractional_exchange_slopes
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
import Definitions.hex_25.hex_b3.Def_DiscreteConvex_MConvexSetsB_IntEmbed
import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Definitions.hex_28.hex_4a.Def_StableFairRandom_Market
import Definitions.hex_0b.hex_15.Def_ConstrainedTrading_MNatConvexSet
import Mathlib
import Definitions.hex_28.hex_18.Def_ConstrainedTrading_MNatConcave
import Definitions.hex_71.hex_64.Def_ConstrainedTrading_concaveExt
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice
import Definitions.hex_1f.hex_22.Def_StableFairRandom_TieBreak
import Theorems.hex_d3.hex_1b.Thm_StableFairRandom_proposition_3_5
import Theorems.hex_28.hex_37.Thm_StableFairRandom_lemma_3_6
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

private theorem contact_exact {E : Type*} [Fintype E] (g : (E → ℤ) → WithBot ℝ)
    (a : ℝ) (p x : E → ℝ) (hu : ∀ t, g t ≤ ↑(a + p ⬝ᵥ intToReal t))
    (hx : x ∈ convexHull ℝ (IntEmbed {t | g t = ↑(a + p ⬝ᵥ intToReal t)})) :
    concaveExt g x = ((a + p ⬝ᵥ x : ℝ) : EReal) := by
  classical
  obtain ⟨μ,hμ,hS,hm⟩ := hull_lottery _ intToReal x hx
  have hd (t) (ht : t ∈ μ.support) : g t ≠ ⊥ := hS t ht ▸ WithBot.coe_ne_bot
  rw [← contact_value g a p x hu μ hμ id hm hS]
  change lotteryValue g μ = _
  rw [expected μ g hd]
  congr 1
  rw [← sum_affine μ.support μ intToReal a p x hμ.2 hm]
  apply Finset.sum_congr rfl
  intro t ht
  dsimp only
  rw [show g t = _ from hS t ht]
  rfl

private theorem ext_usc_convex {E : Type*} [Fintype E] (q : ℕ)
    (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) :
    UpperSemicontinuous (concaveExt g) ∧
      ∀ c : EReal, Convex ℝ {x | c ≤ concaveExt g x} := by
  classical
  let D := {t : E → ℤ | g t ≠ ⊥}
  have hfin : D.Finite := (Set.finite_Icc (0 : E → ℤ) (fun _ => (q : ℤ))).subset
    fun t ht => ⟨fun e => (hb t ht e).1, fun e => (hb t ht e).2⟩
  have hc : IsClosed (convDom g) := ((hfin.image intToReal).isCompact_convexHull ℝ).isClosed
  have hv : Convex ℝ (convDom g) := convex_convexHull ℝ _
  have HH (c : EReal) : IsClosed {x | c ≤ concaveExt g x} ∧ Convex ℝ {x | c ≤ concaveExt g x} := by
    induction c using EReal.rec with
    | bot => simp [convex_univ]
    | top =>
      have H : {x | (⊤ : EReal) ≤ concaveExt g x} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hnb : concaveExt g x ≠ ⊥ := by simp [top_unique h]
        obtain ⟨a,p,hu,hx⟩ := exists_contact _ _ hb _ (mem_dom_hull _ _ hnb)
        rw [contact_exact g a p x hu hx] at h
        exact (EReal.coe_ne_top _) (top_unique h)
      rw [H]
      exact ⟨isClosed_empty, convex_empty⟩
    | coe c =>
      let T := {v : ℝ × (E → ℝ) // ∀ t, g t ≤ ↑(v.1 + v.2 ⬝ᵥ intToReal t)}
      let B (v : T) := {x : E → ℝ | c ≤ v.1.1 + v.1.2 ⬝ᵥ x}
      have eq : {x | (c : EReal) ≤ concaveExt g x} = convDom g ∩ ⋂ v : T, B v := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          have hn : concaveExt g x ≠ ⊥ := fun he => by simp [he] at h
          exact ⟨mem_dom_hull _ _ hn, fun v => EReal.coe_le_coe_iff.mp (h.trans
            (affine_upper g v.1.1 v.1.2 v.2 x))⟩
        · rintro ⟨hx, h⟩
          obtain ⟨a,p,hu,ht⟩ := exists_contact q g hb x hx
          rw [contact_exact g a p x hu ht, EReal.coe_le_coe_iff]
          exact h ⟨(a,p),hu⟩
      rw [eq]
      refine ⟨hc.inter (isClosed_iInter fun v => ?_), hv.inter (convex_iInter fun v => ?_)⟩
      · apply isClosed_le continuous_const
        unfold dotProduct
        fun_prop
      · intro x hx y hy a b ha hbb hab
        change c ≤ v.1.1 + v.1.2 ⬝ᵥ (a • x + b • y)
        change c ≤ v.1.1 + v.1.2 ⬝ᵥ x at hx
        change c ≤ v.1.1 + v.1.2 ⬝ᵥ y at hy
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul]
        simp only [smul_eq_mul]
        nlinarith [mul_nonneg ha (sub_nonneg.mpr hx), mul_nonneg hbb (sub_nonneg.mpr hy),
          congrArg (· * (c - v.1.1)) hab]
  exact ⟨upperSemicontinuous_iff_isClosed_preimage.mpr fun c => (HH c).1, fun c => (HH c).2⟩

private theorem choice_geometry {E : Type*} [Fintype E] (q : ℕ)
    (g : (E → ℤ) → WithBot ℝ) (hb : DomInBox q g) (x : E → ℝ) (hx : 0 ≤ x) :
    (fracChoice g x).Nonempty ∧ IsCompact (fracChoice g x) ∧ Convex ℝ (fracChoice g x) := by
  obtain ⟨hu,hc⟩ := ext_usc_convex q g hb
  obtain ⟨y,hy,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn (Set.nonempty_Icc.mpr hx) isCompact_Icc (hu.upperSemicontinuousOn _)
  have eq : fracChoice g x = Set.Icc 0 x ∩ {z | concaveExt g y ≤ concaveExt g z} := by
    ext z
    constructor
    · intro h
      exact ⟨⟨h.1,h.2.1⟩,h.2.2 y hy.1 hy.2⟩
    · rintro ⟨hz,hh⟩
      exact ⟨hz.1,hz.2,fun w hw hwx => (hm ⟨hw,hwx⟩).trans hh⟩
  rw [eq]
  exact ⟨⟨y,hy,show concaveExt g y ≤ concaveExt g y from le_rfl⟩, isCompact_Icc.inter_right (hu.isClosed_preimage _),
    (convex_Icc _ _).inter (hc _)⟩
section Fair
variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ} {g : (E → ℤ) → WithBot ℝ}
private theorem in_bounds (hb : DomInBox q g) {z : E → ℝ} (hz : concaveExt g z ≠ ⊥) :
    z ∈ Set.Icc 0 (fun _ => (q : ℝ)) := by
  apply convexHull_min _ (convex_Icc _ _) (mem_dom_hull g z hz)
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨fun e => by change (0 : ℝ) ≤ (t e : ℝ); exact_mod_cast (hb t ht e).1, fun e => by change (t e : ℝ) ≤ (q : ℝ); exact_mod_cast (hb t ht e).2⟩

private theorem finite_choice {x z : E → ℝ} (h0 : g 0 ≠ ⊥) (hx : 0 ≤ x)
    (h : z ∈ fracChoice g x) : concaveExt g z ≠ ⊥ := by
  obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp h0
  have H : (v : EReal) ≤ concaveExt g 0 := by
    apply le_sSup
    refine ⟨{0},fun _ => 1,?_,?_⟩
    · simp [IsConvexRep]
    · simp [repValue,← hv, WithBot.recBotCoe]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (H.trans (h.2.2 0 le_rfl hx))

private noncomputable def step (x : E → ℝ) (a : E) (b : Option E) (s : ℝ) :=
  x + s • (chiOpt (some a) - chiOpt b)

private theorem tie_step {x : E → ℝ} (a : E) (b : Option E) (s : ℝ)
    (hne : ∀ j, b = some j → a ≠ j) :
    tieD q (step x a b s) = tieD q x +
       (((q : ℝ) - x a - s)^2 - ((q : ℝ) - x a)^2) +
       b.elim 0 (fun j => ((q : ℝ) - x j + s)^2 - ((q : ℝ) - x j)^2) := by
  classical
  have mask (i : E) (f : E → ℝ) : (∑ j, if j = i then f j else 0) = f i := by simp
  cases b with
  | none =>
    simp only [Option.elim, tieD]
    rw [add_zero]
    rw [← mask a (fun i => ((q : ℝ)-x i-s)^2-((q : ℝ)-x i)^2)]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = a <;> simp [step,chiOpt,hi,Pi.single_eq_of_ne] <;> ring
  | some j =>
    have haj := hne j rfl
    simp only [Option.elim, tieD]
    rw [← mask a (fun i => ((q : ℝ)-x i-s)^2-((q : ℝ)-x i)^2)]
    rw [← mask j (fun i => ((q : ℝ)-x i+s)^2-((q : ℝ)-x i)^2)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = a <;> by_cases hj : i = j <;>
      simp_all [step,chiOpt,Pi.single_eq_of_ne] <;> ring

end Fair
section Caps
variable {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ} {g : (E → ℤ) → WithBot ℝ}
private noncomputable def mv (x : E → ℝ) (a b : Option E) (r : ℝ) :=
  x + r • (chiOpt a - chiOpt b)
private def room (x X : E → ℝ) (a : Option E) := ∀ i, a = some i → x i < X i
private def MinD (q : ℕ) (S : Set (E → ℝ)) (x : E → ℝ) := ∀ y ∈ S, tieD q x ≤ tieD q y
private def Line (g : (E → ℤ) → WithBot ℝ) (x : E → ℝ) (a b : Option E) (s U d : ℝ) :=
  ∀ r, 0 ≤ r → r ≤ s → ((U+r*d : ℝ) : EReal) ≤ concaveExt g (mv x a b r)

private theorem cap_radius {x X : E → ℝ} (hx : x ≤ X) {a : Option E} (b : Option E)
    (hr : room x X a) : ∃ s : ℝ, 0 < s ∧ ∀ r, 0 ≤ r → r ≤ s → mv x a b r ≤ X := by
  classical
  have bd (i : E) : 0 ≤ chiOpt b i := by
    cases b with
    | none => rfl
    | some j => by_cases h : i = j <;> simp [chiOpt,h,Pi.single_eq_of_ne]
  cases a with
  | none =>
    refine ⟨1,one_pos,fun r h _ i => ?_⟩
    have H := bd i
    simp [mv,chiOpt] at *
    nlinarith [hx i,mul_nonneg h H]
  | some j =>
    refine ⟨X j - x j,sub_pos.mpr (hr j rfl),fun r h ht i => ?_⟩
    have H := bd i
    by_cases hi : i = j
    · subst i
      simp [mv,chiOpt] at H ⊢
      nlinarith [mul_nonneg h H]
    · simp [mv,chiOpt,Pi.single_eq_of_ne hi] at H ⊢
      nlinarith [hx i,mul_nonneg h H]

private theorem slope_cap (hb : DomInBox q g) {x X : E → ℝ} {a b : Option E} {s U d : ℝ}
    (hx : x ∈ fracChoice g X) (hs : 0 < s) (hU : concaveExt g x = ↑U)
    (hc : room x X a) (hl : Line g x a b s U d) :
    d ≤ 0 ∧ (0 ≤ d → ∃ t : ℝ, 0 < t ∧ ∀ r, 0 ≤ r → r ≤ t → mv x a b r ∈ fracChoice g X) := by
  obtain ⟨k,hk,hr⟩ := cap_radius hx.2.1 b hc
  let t := min k s
  have ht : 0 < t := lt_min hk hs
  have H (r : ℝ) (hr0 : 0 ≤ r) (hrt : r ≤ t) := hl r hr0 (hrt.trans (min_le_right ..))
  have B (r : ℝ) (hr0 : 0 ≤ r) (hrt : r ≤ t) := (in_bounds hb
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (H r hr0 hrt))).1
  have upper (r : ℝ) (hr0 : 0 ≤ r) (hrt : r ≤ t) :=
    hx.2.2 (mv x a b r) (B r hr0 hrt) (hr r hr0 (hrt.trans (min_le_left ..)))
  have h := (H t ht.le le_rfl).trans (upper t ht.le le_rfl)
  rw [hU,EReal.coe_le_coe_iff] at h
  refine ⟨by by_contra! hd; nlinarith [mul_pos ht hd],?_⟩
  intro hd
  refine ⟨t,ht,fun r hr0 hrt => ⟨B r hr0 hrt,hr r hr0 (hrt.trans (min_le_left ..)),?_⟩⟩
  intro z hz hzx
  apply (hx.2.2 z hz hzx).trans
  rw [hU]
  exact (EReal.coe_le_coe_iff.mpr (by nlinarith [mul_nonneg hr0 hd])).trans (H r hr0 hrt)

private theorem shape_min (hb : DomInBox q g) (h0 : g 0 ≠ ⊥)
    {x X : E → ℝ} (a : E) (b : Option E) (hneq : some a ≠ b)
    (hmin : MinD q (fracChoice g X) x) {s : ℝ} (hs : 0 < s)
    (hl : ∀ r, 0 ≤ r → r ≤ s → mv x (some a) b r ∈ fracChoice g X) :
    ∃ j, b = some j ∧ x j ≤ x a := by
  classical
  have hne : ∀ j, b = some j → a ≠ j := fun j he hj => hneq (hj ▸ he.symm)
  cases b with
  | none =>
    have hc := hl s hs.le le_rfl
    have HX : 0 ≤ X := hc.1.trans hc.2.1
    have H := (in_bounds hb (finite_choice h0 HX hc)).2 a
    change mv x (some a) none s a ≤ (q : ℝ) at H
    simp [mv,chiOpt] at H
    have hh := hmin _ hc
    change tieD q x ≤ tieD q (step x a none s) at hh
    rw [tie_step a none s hne] at hh
    simp only [Option.elim,add_zero] at hh
    exfalso
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr H),sq_pos_of_pos hs]
  | some j =>
    refine ⟨j,rfl,?_⟩
    by_contra! hh
    let r := min s ((x j-x a)/2)
    have hr : 0 < r := lt_min hs (by linarith)
    have hc := hmin _ (hl r hr.le (min_le_left ..))
    change tieD q x ≤ tieD q (step x a (some j) r) at hc
    rw [tie_step a (some j) r hne] at hc
    simp only [Option.elim] at hc
    have hh' : r ≤ (x j-x a)/2 := min_le_right .. 
    nlinarith [mul_pos hr (show 0 < x j - x a - r by linarith)]

private theorem exchange_lines (hb : DomInBox q g) (h0 : g 0 ≠ ⊥) (hg : MNatConcave g)
    {x y : E → ℝ} (hx : concaveExt g x ≠ ⊥) (hy : concaveExt g y ≠ ⊥)
    (a : Option E) (ha : Option.elim' (-∑ e,x e) x a > Option.elim' (-∑ e,y e) y a) :
    ∃ (b : Option E) (s U V d f : ℝ), Option.elim' (-∑ e,x e) x b < Option.elim' (-∑ e,y e) y b ∧
      0 < s ∧ concaveExt g x = ↑U ∧ concaveExt g y = ↑V ∧ 0 ≤ d+f ∧
      Line g x b a s U d ∧ Line g y a b s V f := by
  obtain ⟨b,s,U,V,d,f,hb',hs,hU,hV,hsum,h⟩ := fractional_exchange_slopes q g hb h0 hg x y hx hy a ha
  refine ⟨b,s,U,V,d,f,hb',hs,hU,hV,hsum,?_,fun r hr ht => (h r hr ht).2⟩
  intro r hr ht
  have hh : mv x b a r = x - r • (chiOpt a - chiOpt b) := by simp [mv,smul_sub]; abel
  rw [hh]
  exact (h r hr ht).1
end Caps
private theorem strict_substep {E : Type*} [Fintype E] [DecidableEq E] {q : ℕ}
    {g : (E → ℤ) → WithBot ℝ} (hb : DomInBox q g) {y : E → ℝ} {a b : Option E}
    {V s r : ℝ} (hV : concaveExt g y = ↑V) (hr : 0 < r) (hrs : r ≤ s)
    (hh : concaveExt g y < concaveExt g (mv y a b s)) (hn : concaveExt g (mv y a b r) ≠ ⊥) :
    concaveExt g y < concaveExt g (mv y a b r) := by
  obtain ⟨A,p,hp,hc⟩ := exists_contact q g hb _ (mem_dom_hull g _ hn)
  have H₀ := affine_upper g A p hp y
  have H₁ := hh.trans_le (affine_upper g A p hp _)
  rw [hV,EReal.coe_le_coe_iff] at H₀
  rw [hV,EReal.coe_lt_coe_iff] at H₁
  rw [hV,contact_exact g A p _ hp hc,EReal.coe_lt_coe_iff]
  simp only [mv,dotProduct_add,dotProduct_smul,smul_eq_mul] at H₁ ⊢
  by_cases h : 0 < p ⬝ᵥ (chiOpt a - chiOpt b)
  · linarith [mul_pos hr h]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrs) (le_of_not_gt h)]

theorem solution {A : Type*} [Fintype A] [DecidableEq A] (q : ℕ) (hq : 0 < q)
    (g : (A → ℤ) → WithBot ℝ) (hg : MNatConcave g) (h0 : g 0 ≠ ⊥) (hdom : DomInBox q g)
    (ζ : A → ℝ) (hζ : 0 ≤ ζ) (a : A) (hfix : inducedChoice g ζ = ζ)
    (hne : ζ ≠ inducedChoice g (ζ ⊔ Pi.single a (q : ℝ))) :
    ζ a < inducedChoice g (ζ ⊔ Pi.single a (q : ℝ)) a ∧
    ∃ a' : Option A, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ((∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          concaveExt g ζ < concaveExt g (ζ + ε • (chiOpt (some a) - chiOpt a'))) ∨
        ((∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            concaveExt g (ζ + ε • (chiOpt (some a) - chiOpt a')) = concaveExt g ζ) ∧
          ∀ b, a' = some b → ζ a < ζ b)) := by
  classical
  let X := ζ ⊔ Pi.single a (q : ℝ)
  let x := inducedChoice g X
  have hX : 0 ≤ X := hζ.trans le_sup_left
  obtain ⟨_,_,cons,_,_⟩ := lemma_3_6 q hq g hg h0 hdom
  have P := proposition_3_5 q hq g hg h0 hdom X hX
  have Hx : x ∈ fracChoice g X := P.2.1.1
  have hm : MinD q (fracChoice g X) x := by
    intro z hz
    by_cases he : z = x
    · rw [he]
    · exact (P.2.2.2 z hz he).le
  have ha : ζ a < x a := by
    by_contra! H
    apply hne
    have hle : x ≤ ζ := by
      intro i
      by_cases h : i = a
      · simpa [h] using H
      · have ht := Hx.2.1 i
        change x i ≤ (ζ ⊔ Pi.single a (q : ℝ)) i at ht
        rwa [Pi.sup_apply,Pi.single_eq_of_ne h,sup_eq_left.mpr (show (0 : ℝ) ≤ ζ i from hζ i)] at ht
    exact hfix.symm.trans (cons X ζ hX hζ hle le_sup_left)
  refine ⟨ha,?_⟩
  have Fy : concaveExt g ζ ≠ ⊥ := by
    have H := (proposition_3_5 q hq g hg h0 hdom ζ hζ).2.1.1
    rw [hfix] at H
    exact finite_choice h0 hζ H
  obtain ⟨b,s,U,V,d,f,hb,hs,hU,hV,hdf,h₁,h₂⟩ := exchange_lines hdom h0 hg
    (finite_choice h0 hX Hx) Fy (some a) ha
  have hroom : room x X b := by rintro j rfl; exact (show x j < ζ j from hb).trans_le (le_sup_left (a := ζ) (b := Pi.single a (q : ℝ)) j)
  obtain ⟨hd,flat⟩ := slope_cap hdom Hx hs hU hroom h₁
  have hf : 0 ≤ f := by linarith
  have LB (r : ℝ) (hr : 0 < r) (hrs : r ≤ s) : concaveExt g ζ ≤ concaveExt g (mv ζ (some a) b r) := by
    rw [hV]
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith [mul_nonneg hr.le hf])).trans (h₂ _ hr.le hrs)
  by_cases imp : ∃ t, 0 < t ∧ t ≤ s ∧ concaveExt g ζ < concaveExt g (mv ζ (some a) b t)
  · obtain ⟨t,ht,hts,hi⟩ := imp
    exact ⟨b,t,ht,Or.inl fun r hr hrt => strict_substep hdom hV hr hrt hi
      (ne_bot_of_le_ne_bot Fy (LB r hr (hrt.trans hts)))⟩
  · have eq (r) (hr : 0 < r) (hrs : r ≤ s) : concaveExt g (mv ζ (some a) b r) = concaveExt g ζ :=
      le_antisymm (le_of_not_gt (fun hi => imp ⟨r,hr,hrs,hi⟩)) (LB r hr hrs)
    refine ⟨b,s,hs,Or.inr ⟨eq,?_⟩⟩
    rintro j rfl
    have H := h₂ s hs.le le_rfl
    rw [eq s hs le_rfl,hV,EReal.coe_le_coe_iff] at H
    have hf' : f ≤ 0 := by by_contra! hi; nlinarith [mul_pos hs hi]
    obtain ⟨k,hk,hk'⟩ := flat (by linarith)
    have haj : some j ≠ some a := by rintro ⟨⟩; exact ha.asymm hb
    obtain ⟨e,he,hle⟩ := shape_min hdom h0 j (some a) haj hm hk hk'
    cases he
    exact ha.trans_le hle |>.trans (show x j < ζ j from hb)

