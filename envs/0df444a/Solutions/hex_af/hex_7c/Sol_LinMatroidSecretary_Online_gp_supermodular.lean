-- Prove2me | solution 1 for LinMatroidSecretary.Online.gp_supermodular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:04.319902+00:00
-- url     : https://prove2.me/submissions/c8015928-2a19-42d3-9d85-6894f545e315

import Mathlib
import Definitions.hex_7b.hex_62.Def_LinMatroidSecretary_Online_DimensionLP

open LinMatroidSecretary.Online

namespace ALGgp

variable {F : Type*} [Field F] {d : ℕ}

theorem dimInter_supermod (Z L H : Submodule F (Fin d → F)) :
    dimInter Z L + dimInter Z H ≤ dimInter Z (L ⊓ H) + dimInter Z (L ⊔ H) := by
  unfold dimInter
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Z ⊓ L) (Z ⊓ H)
  have hi : (Z ⊓ L) ⊓ (Z ⊓ H) = Z ⊓ (L ⊓ H) := by
    rw [inf_inf_inf_comm, inf_idem]
  have hs : (Z ⊓ L) ⊔ (Z ⊓ H) ≤ Z ⊓ (L ⊔ H) :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have hm := Submodule.finrank_mono hs
  rw [hi] at h
  have : Module.finrank F ↥(Z ⊓ L) + Module.finrank F ↥(Z ⊓ H) ≤
      Module.finrank F ↥(Z ⊓ (L ⊓ H)) + Module.finrank F ↥(Z ⊓ (L ⊔ H)) := by omega
  exact_mod_cast this

theorem dim_modular (L H : Submodule F (Fin d → F)) :
    (Module.finrank F ↥L : ℝ) + (Module.finrank F ↥H : ℝ) =
      (Module.finrank F ↥(L ⊓ H) : ℝ) + (Module.finrank F ↥(L ⊔ H) : ℝ) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L H
  have : Module.finrank F ↥L + Module.finrank F ↥H =
      Module.finrank F ↥(L ⊓ H) + Module.finrank F ↥(L ⊔ H) := by omega
  exact_mod_cast this

theorem point_supermod {ι : Type*} (v : ι → Fin d → F) (e : ι) (W : Submodule F (Fin d → F))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L H : Submodule F (Fin d → F)) :
    (dimInter W L + q * Delta v e W L) + (dimInter W H + q * Delta v e W H) ≤
      (dimInter W (L ⊓ H) + q * Delta v e W (L ⊓ H)) +
        (dimInter W (L ⊔ H) + q * Delta v e W (L ⊔ H)) := by
  unfold Delta
  have h1 := dimInter_supermod W L H
  have h2 := dimInter_supermod (W ⊔ Submodule.span F {v e}) L H
  have a1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq1)
  have a2 := mul_le_mul_of_nonneg_left h2 hq0
  nlinarith

end ALGgp

theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι]
    [LinearOrder ι] (v : ι → Fin d → F) (X : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hkX : k < X.card)
    (μ : ι → Dist F d) (hμ : StandingFamily v X k μ)
    (p : ι → Submodule F (Fin d → F) → ℝ) (hp : InP v X k μ p)
    (L H : Submodule F (Fin d → F)) (hL : L ≤ spanOf v X) (hH : H ≤ spanOf v X) :
    gp v X k μ p L + gp v X k μ p H ≤ gp v X k μ p (L ⊓ H) + gp v X k μ p (L ⊔ H) := by
  have key : ∀ M : Submodule F (Fin d → F), gp v X k μ p M =
      -((X.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥M : ℝ) +
        ∑ e ∈ X, ∑ W ∈ (μ e).support, μ e W * (dimInter W M + p e W * Delta v e W M) := by
    intro M
    unfold gp ue expect
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    ring
  rw [key, key, key, key]
  have hmod := ALGgp.dim_modular L H
  have hsum : ∑ e ∈ X, ∑ W ∈ (μ e).support, μ e W * (dimInter W L + p e W * Delta v e W L) +
      ∑ e ∈ X, ∑ W ∈ (μ e).support, μ e W * (dimInter W H + p e W * Delta v e W H) ≤
      ∑ e ∈ X, ∑ W ∈ (μ e).support, μ e W * (dimInter W (L ⊓ H) + p e W * Delta v e W (L ⊓ H)) +
      ∑ e ∈ X, ∑ W ∈ (μ e).support, μ e W *
        (dimInter W (L ⊔ H) + p e W * Delta v e W (L ⊔ H)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun e he => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun W hW => ?_)
    have hμW : 0 ≤ μ e W := (hμ e he).1.1 W
    have hpW := hp.1 e he W hW
    have := ALGgp.point_supermod v e W (p e W) hpW.1 hpW.2 L H
    have := mul_le_mul_of_nonneg_left this hμW
    linarith [mul_add (μ e W) (dimInter W L + p e W * Delta v e W L)
      (dimInter W H + p e W * Delta v e W H),
      mul_add (μ e W) (dimInter W (L ⊓ H) + p e W * Delta v e W (L ⊓ H))
      (dimInter W (L ⊔ H) + p e W * Delta v e W (L ⊔ H))]
  have hc : -((X.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥L : ℝ) +
      -((X.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥H : ℝ) =
      -((X.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥(L ⊓ H) : ℝ) +
      -((X.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥(L ⊔ H) : ℝ) := by
    rw [← mul_add, ← mul_add, hmod]
  linarith
