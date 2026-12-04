-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.pair_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:06:34.329146+00:00
-- url     : https://prove2.me/submissions/5bae5a67-6bb1-4dc1-b937-5e721891b97d

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Theorems.hex_03.hex_12.Thm_Formalism_L2_G_RelativeIndexFlags_incl_int
import Theorems.hex_bc.hex_da.Thm_Formalism_L2_G_RelativeIndexFlags_sigR_mem
import Theorems.hex_99.hex_ef.Thm_Formalism_L2_G_RelativeIndexFlags_hform_incl
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f9.hex_46.Thm_Formalism_UG_P_csDual_hform_add_left
import Theorems.hex_00.hex_da.Thm_Formalism_UG_P_csDual_hform_smul_left
import Theorems.hex_b5.hex_a1.Thm_Formalism_UG_P_csDual_hform_zero_left
import Theorems.hex_ee.hex_38.Thm_PI_SelfDualLoc_W_hform_incl
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution (M : Submodule (𝓞 E) (Fin n → E)) (x : Fin n → E) (hx : x ∈ dualSet (σ : E →+* E) J M)
    (u : Fin n → E ⊗[F] v.adicCompletion F) (hu : u ∈ latS (F := F) (v.adicCompletion F) (intV E v) M) :
    hform (sigR σ (v.adicCompletion F)) (J.map (inclE (F := F) (v.adicCompletion F))) u
      (fun i => inclE (F := F) (v.adicCompletion F) (x i)) ∈ intV E v := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, hy, rfl⟩ := hu
    rw [hform_incl]
    obtain ⟨b, hb⟩ := hx y hy
    rw [← hb]
    exact incl_int v b
  | zero => rw [Formalism.UG.P.csDual_hform_zero_left]; exact zero_mem _
  | add u w _ _ hu hw => rw [Formalism.UG.P.csDual_hform_add_left]; exact add_mem hu hw
  | smul s u _ hu =>
    rw [Subring.smul_def, Formalism.UG.P.csDual_hform_smul_left]
    exact mul_mem (sigR_mem v σ s.2) hu
end Formalism.L2.G.RelativeIndexFlags
