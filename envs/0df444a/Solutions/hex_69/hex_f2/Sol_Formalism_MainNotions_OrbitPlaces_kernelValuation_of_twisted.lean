-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.kernelValuation_of_twisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:27:52.568616+00:00
-- url     : https://prove2.me/submissions/870b45bd-64d0-428e-ba9b-6bc34401f2c1

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_2d.hex_ca.Thm_Formalism_MainNotions_OrbitPlaces_K_heq
import Theorems.hex_25.hex_9d.Thm_Formalism_MainNotions_OrbitPlaces_eMu0_symm_loc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
variable {Dx : DivX D} {T : TwForms D}
namespace Formalism.MainNotions.OrbitPlaces
theorem _root_.solution (T : TwForms D) (u : D.what₂.Word) (w : D.what₂.places.Pl) {i : ℕ} (hi : i < D.R.m) {s : ℝ}
    (h : KGeTw T u D.what₂.mu0 w i s) : KGe0 D u w i s := by
  intro x hx
  obtain ⟨y', e', a, z', hz', rfl, ha⟩ := h _ ((T.eMu0_lat u i hi.le x).1 hx)
  refine ⟨(T.eMu0 u (i + 1) hi).symm (a • z'), ?_, a, (T.eMu0 u (i + 1) hi).symm z',
    eMu0_symm_loc T u w (i + 1) hi z' hz', by rw [map_smul], ha⟩
  have h1 := T.eMu0_emb u (i + 1) hi ((T.eMu0 u (i + 1) hi).symm (a • z'))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h3 := K_heq (D.memberColumns_twistedChain_base u) i (T.eMu0_emb u i hi.le x)
  exact eq_of_heq (h1.symm.trans ((heq_of_eq e').trans h3))
end Formalism.MainNotions.OrbitPlaces
