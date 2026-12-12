-- Prove2me | solution 1 for GlobalTheory.CplRat.levAt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:36.445565+00:00
-- url     : https://prove2.me/submissions/6bb3c405-d579-4bff-8ba2-d7d847b23500

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_f0.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChartBaseRepresentativePenultimateStep
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetsRightTranslateInFramesTypePrime
import Definitions.hex_e6.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BaseCosetRepIntegralAfterScalingAtBadPrime
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_5f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOne
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FirstCoupledStepDatumRationalUnitaryEquivariant
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
noncomputable section
open GlobalTheory GlobalTheory.CplRat
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ}
namespace GlobalTheory.CplRat
theorem _root_.solution {n : ℕ} (Λ : LevFam X.E X.K n Pr.vGs) (Θ : LevQFam X.E X.K n (QE sel (mu : Chr X.F X.E X.K))) (P : rowSG Pr sel mu)
    (k : GLint X.E n P.1) (hr : GlobalTheory.TopStep.redGL n P.1 k = 1) (h1 : P.1 ∉ Pr.vGs → k = 1) : GlobalTheory.TopLaw.LevAt Λ Θ P k 1 := by
  refine ⟨fun hP => ?_, fun hQ hP => ?_⟩
  · have hm : GlobalTheory.TopStep.redGL n P.1 k ∈ (Λ ⟨P.1, hP⟩).H := by rw [hr]; exact one_mem _
    refine ⟨hm, ?_⟩
    rw [show (⟨_, hm⟩ : (Λ ⟨P.1, hP⟩).H) = 1 from Subtype.ext hr, map_one]
  · obtain rfl := h1 hP
    exact ⟨one_mem _, (map_one _).symm⟩
end GlobalTheory.CplRat
