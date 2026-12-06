-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Vf.at_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:03.314476+00:00
-- url     : https://prove2.me/submissions/746b7c9a-fdb2-4aea-83a3-9481b5021468

import Definitions.hex_a7.hex_13.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExistsPowIdem
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_bc.hex_7f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Inertof
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_44.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdeleCharacterEqOneIntegralUnitsUnramifiedAdelic
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_c8.hex_55.Thm_GlobalTheory_VacAny_at_add
import Theorems.hex_5a.hex_c3.Thm_GlobalTheory_VacAny_at_zero
import Theorems.hex_0f.hex_af.Thm_PositivityTheory_ThKH_Iwas_at_add
import Theorems.hex_1c.hex_29.Thm_PositivityTheory_ThKH_Iwas_at_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Vf
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas GlobalTheory.Doubling
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
namespace PositivityTheory.ThKG.Loc.Cone.Vf
theorem _root_.solution {M : Matrix (Fin n) (Fin n) (AE F E)} (hM : At (evFin F v) (M - 1)) : At (evFin F v) (M.det - 1) := by
  let I : Ideal (AE F E) :=
    { carrier := {z | At (evFin F v) z}
      add_mem' := at_add
      zero_mem' := at_zero
      smul_mem' := fun c z hz u hu => by rw [smul_eq_mul, ← mul_smul_comm, hz u hu, mul_zero] }
  have : (Ideal.Quotient.mk I).mapMatrix M = 1 := by
    rw [← map_one (Ideal.Quotient.mk I).mapMatrix]
    ext i j
    exact Ideal.Quotient.eq.2 fun u hu => congrFun (congrFun (hM u hu) i) j
  have h2 : Ideal.Quotient.mk I M.det = Ideal.Quotient.mk I 1 := by rw [RingHom.map_det, this, Matrix.det_one, map_one]
  exact Ideal.Quotient.eq.1 h2
end PositivityTheory.ThKG.Loc.Cone.Vf
