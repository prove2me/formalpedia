-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.measEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:39:47.859464+00:00
-- url     : https://prove2.me/submissions/a403a53c-a91a-4db8-9663-1b0e28f4c15c

import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubTate
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Theorems.hex_5e.hex_72.Thm_PositivityTheory_ThKG_Loc_Cone_inf_io
import Theorems.hex_44.hex_9e.Thm_PositivityTheory_ThKG_Loc_Cone_io_idem
import Theorems.hex_89.hex_33.Thm_PositivityTheory_ThKG_Loc_Cone_sysI
import Theorems.hex_e0.hex_6d.Thm_PositivityTheory_ThKG_Loc_Cone_co_I
import Theorems.hex_e4.hex_f7.Thm_PositivityTheory_ThKG_Loc_Cone_idAt_eq
import Theorems.hex_6b.hex_a6.Thm_PositivityTheory_ThKG_Loc_Cone_units_eq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_42.hex_89.Thm_PositivityTheory_ThKG_Fub_Sys_closed
import Theorems.hex_f6.hex_69.Thm_PositivityTheory_ThKG_Fub_exists_haar
import Theorems.hex_f4.hex_12.Thm_PositivityTheory_ThKG_Loc_Cone_at_fin_iff
import Theorems.hex_f7.hex_79.Thm_PositivityTheory_ThKG_Loc_Cone_at_inf_iff
import Theorems.hex_e9.hex_76.Thm_PositivityTheory_ThKG_Loc_Cone_borelUA
import Theorems.hex_0b.hex_ba.Thm_PositivityTheory_ThKG_Loc_Cone_co_U
import Theorems.hex_a2.hex_1e.Thm_PositivityTheory_ThKG_Loc_Cone_gd_idem
import Theorems.hex_71.hex_d5.Thm_PositivityTheory_ThKG_Loc_Cone_gd_real
import Theorems.hex_fc.hex_c8.Thm_PositivityTheory_ThKG_Loc_Cone_idem_idem
import Theorems.hex_52.hex_01.Thm_PositivityTheory_ThKG_Loc_Cone_kAt_eq
import Theorems.hex_a7.hex_70.Thm_PositivityTheory_ThKG_Loc_Cone_real_idem
import Theorems.hex_4f.hex_2a.Thm_PositivityTheory_ThKG_Loc_Cone_stab_compact
import Theorems.hex_f0.hex_5a.Thm_PositivityTheory_ThKG_Loc_Cone_sysU
import Theorems.hex_f9.hex_a3.Thm_PositivityTheory_ThKG_Loc_Cone_ua_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub GlobalTheory.Doubling
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
attribute [local instance] id_lc id_sc id_borel
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (hS : StabEx) : MeasEx := by
  intro F E _ _ _ _ _ σ B n X r s hB hX K hK
  haveI := (ua_top (σ := σ) X.J).1
  haveI := (ua_top (σ := σ) X.J).2
  haveI := borelUA (σ := σ) X.J
  have hc := stab_compact hS hB hX hK
  have sy := sysU hK hc
  have ei := kAt_eq K (evI F) real_idem fun _ => at_inf_iff
  have ef := fun v => kAt_eq K (evFin F v) (idem_idem v) fun _ => at_fin_iff
  have di := idAt_eq (E := E) (evI F) real_idem fun _ => at_inf_iff
  have df := fun v => idAt_eq (E := E) (evFin F v) (idem_idem v) fun _ => at_fin_iff
  have h1 : ∀ {a}, Gd a → ∀ S, S = part (PU σ X.J) K a → ∃ μ : Measure S, μ.IsHaarMeasure ∧ μ Set.univ = 1 := by
    rintro a ha S rfl
    exact exists_haar _ (sy.closed ha) Set.univ trivial (co_U hK hc ha).1 (co_U hK hc ha).2
  have h2 : ∀ S : Subgroup (AE F E)ˣ, ∀ P : Set S, (∃ μ : Measure S, μ.IsHaarMeasure ∧ μ P = 1) →
      ∃ μ : @Measure S (borel _), @Measure.IsHaarMeasure _ _ _ (borel _) μ ∧ μ P = 1 := fun S P h => by
    have : borel S = Subtype.instMeasurableSpace := (@BorelSpace.measurable_eq S _ Subtype.instMeasurableSpace (Subtype.borelSpace _)).symm
    rw [this]; exact h
  choose kf hkf using fun v => h1 (gd_idem v) _ (ef v)
  obtain ⟨ki, hki⟩ := h1 gd_real _ ei
  have h3 : ∀ v, ∃ μ : Measure (idAt E (evFin F v)), μ.IsHaarMeasure ∧ μ {l | l.1 ∈ (UI F E : Set (AE F E)ˣ)} = 1 := fun v => by
    have h := co_I (E := E) (io_idem (idem_idem v)) (inf_io rfl)
    have hcl := sysI.closed (io_idem (E := E) (idem_idem v))
    rw [CO, ← df v] at h
    rw [← df v] at hcl
    exact exists_haar _ hcl _ (UI F E).one_mem h.1 h.2
  choose xf hxf using fun v => h2 _ _ (h3 v)
  haveI : LocallyCompactSpace (idAt E (evI F)) := by
    have hcl := sysI.closed (io_idem (E := E) (real_idem (F := F)))
    rw [← di] at hcl; exact hcl.locallyCompactSpace
  letI : MeasurableSpace (idAt E (evI F)) := borel _
  haveI : BorelSpace (idAt E (evI F)) := ⟨rfl⟩
  exact ⟨⟨kf, xf, ki, Measure.haar⟩, hkf, fun v => ⟨(hxf v).1, by rw [units_eq]; exact (hxf v).2⟩, hki.1, inferInstance⟩
end PositivityTheory.ThKG.Loc.Cone
