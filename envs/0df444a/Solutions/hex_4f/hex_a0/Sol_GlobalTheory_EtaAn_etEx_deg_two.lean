-- Prove2me | solution 1 for GlobalTheory.EtaAn.etEx_deg_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:27:15.745481+00:00
-- url     : https://prove2.me/submissions/56cb54a4-19ec-4d0a-b626-19b250ab64c1

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_8f.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostSize
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_5e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsCuspFormFourClausesExplicitConstantStatement
import Definitions.hex_dc.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_LogCardComponentsLeOfRowsBoundStatement
import Definitions.hex_e5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ArchimedeanBoundTotalConstantSize
import Definitions.hex_61.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_EtaleExtensionDegreeTwoConstants
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_7c.hex_89.Thm_Formalism_L2_Pj_hostSize_f
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a9.hex_4b.Thm_GlobalTheory_EtaAn_archimedeanBoundTotalConstant_size
import Theorems.hex_2d.hex_25.Thm_GlobalTheory_T_exists_cuspForm_four_clauses_explicitConstant
import Theorems.hex_4f.hex_c2.Thm_GlobalTheory_T_log_card_components_le_of_rows_bound
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
namespace GlobalTheory.EtaAn
private lemma etexnum_one_le_rd (E : Type) [Field E] [NumberField E] [IsCMField E] : 1 ≤ I2.PT.rd E := by
  unfold I2.PT.rd
  refine Real.one_le_rpow ?_ (by positivity)
  have h : (1 : ℤ) ≤ |NumberField.discr E| := Int.one_le_abs (NumberField.discr_ne_zero E)
  exact_mod_cast h
end GlobalTheory.EtaAn
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.EtaForm GlobalTheory.EtaAn
open GlobalTheory GlobalTheory.EtaAn
namespace GlobalTheory.EtaAn
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (large₂ : SizeData₂ D), (2 ≤ large₂.sc.L ∧ Real.log D.R.r ≤ large₂.sc.L ∧ Real.log D.host.rdE ≤ 2 * large₂.sc.L ∧ Real.log D.R.f ≤ 2 * large₂.sc.L ∧ (∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) ∧ 16 ≤ D.R.f) → ∀ (DF q : ℕ) (R0 : ℝ), RunOK D.host.E D.R.r DF q R0 D.R.m → 1 ≤ q → Real.log q ≤ 70 * large₂.sc.L → ETEx h (WeightFamilies.PPv D large₂ 200000 2) (EtArch h (I2.th (E := D.host.E) q R0) (200000 * zBase large₂ ^ 2)) := by
  intro D T h large₂ hrows DF q R0 hrun hq lq
  have hP : WeightFamilies.PPv D large₂ 200000 2 = 200000 * zBase large₂ ^ 2 := by
    unfold WeightFamilies.PPv
    rw [Real.rpow_two]
  rw [hP]
  refine GlobalTheory.T.exists_cuspForm_four_clauses_explicitConstant D T h DF q R0 _ _ hrun (fun j hj => ?_) (by positivity)
  rw [min_self]
  have hN := GlobalTheory.T.log_card_components_le_of_rows_bound D T h large₂ hrows j hj T.σ₀ T.good_σ₀
  obtain ⟨hL, lr, lρ, lf, -, hf⟩ := hrows
  have hm := D.R.two_le_m
  have hk := D.R.f_le_k
  have hn : 1 ≤ D.R.n := Formalism.HC.Frame.ord_pos _
  have hmr : D.R.m ≤ D.R.r := by
    unfold Ranks.r
    unfold Ranks.n at hn
    omega
  have hz : zBase large₂ = (I2.PT.f D.host.E : ℝ) * D.R.r * large₂.sc.L := by
    rw [hostSize_f]; rfl
  rw [hz] at hN ⊢
  exact (archimedeanBoundTotalConstant_size D.host.E D.R.r q D.R.m _ large₂.sc.L hL (by rw [hostSize_f]; omega) (by omega) (by omega) hmr hq
    (etexnum_one_le_rd _) lρ (by rw [hostSize_f]; exact lf) lr lq hN).2
end GlobalTheory.EtaAn
