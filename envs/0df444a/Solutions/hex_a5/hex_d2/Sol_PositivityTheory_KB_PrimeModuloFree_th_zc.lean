-- Prove2me | solution 1 for PositivityTheory.KB.PrimeModuloFree.th_zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:44:10.687673+00:00
-- url     : https://prove2.me/submissions/a76377c8-e5f5-4f4e-a110-8221d37c3a08

import Definitions.hex_ca.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStar
import Definitions.hex_ca.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveDiscriminants_IsPrimCmap
import Mathlib
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_ExistsNsmulEqZeroOfTmul
import Definitions.hex_a4.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TensorPrimeModuli_SBStarOf
import Theorems.hex_76.hex_b1.Thm_PositivityTheory_KB_LargePrimeDiscriminant_isCyc_cmap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix UpperTheory.V.KT UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PrimeModuloFree
open LargePrimeDiscriminant
namespace PositivityTheory.KB.PrimeModuloFree
theorem _root_.solution {k : ℕ} (θ : ∀ (G : Type) [Group G], LinearMap.ker (bd G k) →ₗ[ℝ] ℝ ⊗[ℤ] grpH G (k + 1))
    (hθn : ∀ (G H : Type) [Group G] [Group H] (f : G →* H) (z : LinearMap.ker (bd G k)) (z' : LinearMap.ker (bd H k)),
      z'.1 = cmap f (k + 1) z.1 → θ H z' = LinearMap.baseChange ℝ (grpHMap f (k + 1)).hom (θ G z))
    (hC : SChain) (R : Type) [CommRing R] {l : ℕ} (hl : 0 < l) {n : ℕ} (z : Chn (GL (Fin n) R) (k + 1))
    (hz : IsCyc z) (x : grpH (GL (Fin n) R) (k + 1)) (hx : θ _ ⟨z, hz⟩ = (1 : ℝ) ⊗ₜ x) :
    ∀ t, θ _ ⟨zc R hl z t, isCyc_zc hC R hl hz t⟩ = (1 : ℝ) ⊗ₜ zSeq R hl x t
  | 0 => hx
  | t + 1 => by
    have ih := solution θ hθn hC R hl z hz x hx t
    have hc := isCyc_zc hC R hl hz t
    have hs : lev l n t ≤ l * lev l n t := Nat.le_mul_of_pos_left (lev l n t) hl
    change θ (GL (Fin (l * lev l n t)) R) ⟨zc R hl z (t + 1), isCyc_zc hC R hl hz (t + 1)⟩ =
      (1 : ℝ) ⊗ₜ[ℤ] (zSeq R hl x (t + 1) : grpH (GL (Fin (l * lev l n t)) R) (k + 1))
    have e : (⟨zc R hl z (t + 1), isCyc_zc hC R hl hz (t + 1)⟩ : LinearMap.ker (bd (GL (Fin (l * lev l n t)) R) k)) =
        ⟨cmap (psi R l (lev l n t)) (k + 1) (zc R hl z t), isCyc_cmap hC _ hc⟩ -
          ((l : ℝ) ^ (t + 2)) • ⟨cmap (stab R (lev l n t) (l * lev l n t) hs) (k + 1) (zc R hl z t),
            isCyc_cmap hC _ hc⟩ := rfl
    rw [e, map_sub, map_smul, hθn _ _ (psi R l (lev l n t)) ⟨_, hc⟩ _ rfl,
      hθn _ _ (stab R (lev l n t) (l * lev l n t) hs) ⟨_, hc⟩ _ rfl, ih,
      LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
    change _ = (1 : ℝ) ⊗ₜ ((grpHMap (psi R l (lev l n t)) (k + 1)).hom (zSeq R hl x t) -
      l ^ (t + 2) • (grpHMap (stab R (lev l n t) (l * lev l n t) hs) (k + 1)).hom (zSeq R hl x t))
    rw [TensorProduct.tmul_sub]
    congr 1
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact (map_nsmul (TensorProduct.mk ℤ ℝ _ 1) _ _).symm
end PositivityTheory.KB.PrimeModuloFree
