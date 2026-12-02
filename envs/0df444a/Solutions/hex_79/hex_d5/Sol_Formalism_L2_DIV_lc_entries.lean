-- Prove2me | solution 1 for Formalism.L2.DIV.lc_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:15:51.359357+00:00
-- url     : https://prove2.me/submissions/3cce8366-8e2d-4684-a06c-6b105643b8ca

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4b.hex_36.Def_Lemmata_GeneralBFactSecondBisAlt_Imports
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Theorems.hex_67.hex_5f.Thm_Formalism_L2_DIV_lc_le_locP
import Theorems.hex_6a.hex_57.Thm_Formalism_L2_DIV_smul_mem_localized_iff
import Theorems.hex_e5.hex_e1.Thm_Formalism_L2_DIV_lc_col_mem_colLat
import Theorems.hex_61.hex_61.Thm_Formalism_L2_DIV_mem_localized_columnLattice_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {M M' : Submodule (𝓞 K) (Fin n → K)} {B B' : GL (Fin n) K}
    (hB : IsBasisAt w M B) (hB' : IsBasisAt w M' B') (d : 𝓞 K)
    (hd : ∀ x ∈ M, d • x ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal M') (a b : Fin n) :
    algebraMap (𝓞 K) K d * ((B'⁻¹ * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (1 : Submodule (𝓞 K) K) := by
  have h1 : (fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a b) ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal M := by
    rw [hB]
    exact lc_le_locP w _ (lc_col_mem_colLat B b)
  obtain ⟨s, hs, h2⟩ := h1
  have h3 := hd _ h2
  rw [hB', smul_comm, smul_mem_localized_iff w _ hs, mem_localized_columnLattice_iff] at h3
  have h4 := h3 a
  rw [Matrix.mulVec_smul, Pi.smul_apply, Algebra.smul_def] at h4
  have e : (((B'⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ fun a : Fin n => (B : Matrix (Fin n) (Fin n) K) a b) a
      = ((B'⁻¹ * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b := by
    rw [Units.val_mul, Matrix.mul_apply]
    rfl
  rwa [e] at h4
end Formalism.L2.DIV
