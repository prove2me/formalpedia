-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.chi_inv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:33:58.246934+00:00
-- url     : https://prove2.me/submissions/af3dbb05-ba45-49f6-b9a3-f5f80da86c57

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Theorems.hex_d2.hex_84.Thm_PI_UnitaryGroupMassFormula_IAT_rootOfUnity_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
  IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (hC : LocalLatticeBases.ChiFin0 T) (w : D.what₂.places.Pl) (κ : T.cls0.lev.U) :
    ∃ r ∈ intW D.what₂.places w, D.what₂.embLL r = ((((T.cls0.lev.chi κ)⁻¹ : ℂˣ)) : ℂ) := by
  obtain ⟨n, hn, H⟩ := hC
  obtain ⟨hpow, r, hr⟩ := H 0 (Nat.zero_le _) rfl κ
  have hrn : r ^ n = 1 := by
    apply D.what₂.embLL.injective
    rw [map_pow, hr, map_one]
    exact hpow
  refine ⟨r⁻¹, rootOfUnity_int w r⁻¹ hn (by rw [inv_pow, hrn, inv_one]), ?_⟩
  rw [map_inv₀, hr, Units.val_inv_eq_inv_val]
  rfl
end PI.UnitaryGroupMassFormula.IAT
