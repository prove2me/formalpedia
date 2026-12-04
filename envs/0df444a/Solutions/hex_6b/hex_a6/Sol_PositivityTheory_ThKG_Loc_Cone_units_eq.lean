-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.units_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:30:11.268493+00:00
-- url     : https://prove2.me/submissions/34bf3e50-cdbe-4654-b715-d6872d2b437c

import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Definitions.hex_5c.hex_9e.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubTate
import Definitions.hex_d2.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrdLEqNegLog
import Definitions.hex_a6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormCmExtensionSplitPlaceEqZpow
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IntegralFiniteAdeleCompactClosedMultiples
import Definitions.hex_f2.hex_ea.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ContinuousFc
import Theorems.hex_5e.hex_72.Thm_PositivityTheory_ThKG_Loc_Cone_inf_io
import Theorems.hex_44.hex_9e.Thm_PositivityTheory_ThKG_Loc_Cone_io_idem
import Theorems.hex_e0.hex_6d.Thm_PositivityTheory_ThKG_Loc_Cone_co_I
import Theorems.hex_e4.hex_f7.Thm_PositivityTheory_ThKG_Loc_Cone_idAt_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8f.hex_24.Thm_PositivityTheory_ThKG_Fub_pow_mem_of_compact
import Theorems.hex_f4.hex_12.Thm_PositivityTheory_ThKG_Loc_Cone_at_fin_iff
import Theorems.hex_fc.hex_c8.Thm_PositivityTheory_ThKG_Loc_Cone_idem_idem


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
theorem _root_.solution (v : Pl F) : {l : idAt E (evFin F v) | IsCompact (closure (Subgroup.zpowers l : Set (idAt E (evFin F v))))} =
    {l | l.1 ∈ (UI F E : Set (AE F E)ˣ)} := by
  have h := co_I (E := E) (io_idem (idem_idem v)) (inf_io rfl)
  rw [CO, ← idAt_eq (evFin F v) (idem_idem v) fun _ => at_fin_iff] at h
  refine Set.ext fun l => ⟨fun hl w => ?_, fun hl => h.1.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.1.isClosed)⟩
  · obtain ⟨k, hk, hm⟩ := pow_mem_of_compact ((UI F E).subgroupOf _) h.2 hl fun n =>
      subset_closure (Subgroup.npow_mem_zpowers l n)
    have h1 : vw w (l.1 ^ k) = 1 := hm w
    rw [vw, Units.val_pow_eq_pow_val, map_pow, map_pow] at h1
    exact (pow_eq_one_iff_of_nonneg zero_le' hk.ne').1 h1
  · rintro _ ⟨n, rfl⟩
    exact (UI F E).zpow_mem hl n
end PositivityTheory.ThKG.Loc.Cone
