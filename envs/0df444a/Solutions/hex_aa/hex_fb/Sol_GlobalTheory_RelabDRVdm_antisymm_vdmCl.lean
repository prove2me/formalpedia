-- Prove2me | solution 1 for GlobalTheory.RelabDRVdm.antisymm_vdmCl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T01:22:35.447499+00:00
-- url     : https://prove2.me/submissions/5b32fbf9-9cad-4a1c-8d76-cc85eb12d818

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
import Theorems.hex_bd.hex_e9.Thm_GlobalTheory_RelabDRVdm_rootDiscr_eq
import Theorems.hex_d9.hex_6f.Thm_GlobalTheory_RelabDRVdm_aeval_vdmCl
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_RelabDRVdm_prod_fact
import Theorems.hex_14.hex_00.Thm_GlobalTheory_RelabDRVdm_antisymm_C_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_4d.hex_f2.Thm_GlobalTheory_FlagPullSquare_antisymm_rootDiscr
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDRVdm
open Classical
variable {D : D7} (O : Setup D)
namespace GlobalTheory.RelabDRVdm
theorem _root_.solution : ∀ (D : D7) (O : Setup D),
    GlobalTheory.GoodMetric.antisymm (aeval (GlobalTheory.RelabDR.rootSub O) (GlobalTheory.CovTestDR.vdmCl D.what₂.Tau O.N O.j)) =
      GlobalTheory.GoodMetric.rootDiscr O.S.Dw.mult := by
  intro D O
  rw [aeval_vdmCl, ← rootDiscr_eq, antisymm_C_mul, GlobalTheory.FlagPullSquare.antisymm_rootDiscr, smul_eq_C_mul,
    ← mul_assoc, ← C_mul]
  have hf : (∏ σ, ((O.S.Dw.mult σ).factorial : ℝ)) =
      ((O.j.factorial : ℝ) * ((O.N - O.j).factorial : ℝ)) ^ Fintype.card D.what₂.Tau := by
    rw [← Nat.cast_prod, prod_fact]
    push_cast
    rfl
  rw [hf, ← mul_pow]
  have h1 : (O.j.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((O.N - O.j).factorial : ℝ) ≠ 0 := by positivity
  rw [show (O.j.factorial : ℝ)⁻¹ * ((O.N - O.j).factorial : ℝ)⁻¹ * ((O.j.factorial : ℝ) * ((O.N - O.j).factorial : ℝ)) = 1
    by field_simp, one_pow, C_1, one_mul]
end GlobalTheory.RelabDRVdm
