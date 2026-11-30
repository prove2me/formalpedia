-- Prove2me | solution 1 for GlobalTheory.EtC.KumUnit.pi_unitSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T01:38:08.94445+00:00
-- url     : https://prove2.me/submissions/72170d3f-45a0-46e0-be38-14d4c65c9d96

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_86.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonSecOfSubsingleton
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerClassOfUnitCocycleNaturalAdditiveStatement
import Definitions.hex_42.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsGlueOfLocallyUniqueStatement
import Definitions.hex_9c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleLocalRootOfUnitOfKummerStatement
import Definitions.hex_f0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSplittingDifferenceMulRootOfUnityStatement
import Definitions.hex_d4.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerConnectingUnitClassEqKummerClass
import Theorems.hex_60.hex_ac.Thm_GlobalTheory_EtC_KumUnit_unitSec_res
import Theorems.hex_ed.hex_0e.Thm_GlobalTheory_EtC_KumUnit_unitSec_pow
import Theorems.hex_56.hex_d1.Thm_GlobalTheory_EtC_KumUnit_map_zsmul_id
import Theorems.hex_23.hex_f0.Thm_GlobalTheory_EtC_KumUnit_isUnit_q_res
import Theorems.hex_aa.hex_37.Thm_GlobalTheory_EtC_ClsSpec_map_res
import Theorems.hex_59.hex_14.Thm_GlobalTheory_EtC_CupSpec_map_res
import Theorems.hex_0b.hex_2d.Thm_GlobalTheory_EtC_KumRoots_unitSec_pow
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_EtC_Stair_map_res
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_EtC_TwMulInj_map_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumUnit
open GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.KumUnit
theorem _root_.solution {q : ℕ} (κ : Tz q ⟶ Gm) (h0 : κ ≫ ((q : ℤ) • 𝟙 Gm) = 0)
    (h5 : ∀ (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → Function.Bijective (Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) (U := U)))
    {X : Scheme.{0}} (u : (Γ(X, ⊤))ˣ) (c : Sec (cokernel κ) X) (hq : IsUnit (q : Γ(X, ⊤)))
    (hc : Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) c = unitSec u) {V : Scheme.{0}} (y : V ⟶ X) (v : (Γ(V, ⊤))ˣ)
    (hv : v ^ q = Units.map y.appTop.hom.toMonoidHom u) : Sec.map (cokernel.π κ) (unitSec v) = Sec.res y c := by
  apply (h5 V (isUnit_q_res y hq)).1
  have e1 : Sec.map (cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) (Sec.map (cokernel.π κ) (unitSec v)) =
      Sec.map (cokernel.π κ ≫ cokernel.desc κ ((q : ℤ) • 𝟙 Gm) h0) (unitSec v) := rfl
  rw [e1, cokernel.π_desc, map_zsmul_id, ← map_res, hc, unitSec_res, ← hv, unitSec_pow, natCast_zsmul]
end GlobalTheory.EtC.KumUnit
