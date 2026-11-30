-- Prove2me | solution 1 for PI.VolSemiDirect.W.Md.heisenberg_coordinates_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:20.69792+00:00
-- url     : https://prove2.me/submissions/c490fd4e-14d6-42bb-9d5d-74e63f43ae4c

import Mathlib
import Definitions.hex_fd.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModHomeo
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_2a.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CoordAll
import Theorems.hex_c3.hex_53.Thm_PI_VolSemiDirect_W_Lc_tensor_adele_topology_holds
import Theorems.hex_ec.hex_6e.Thm_PI_VolSemiDirect_W_Md_phi_conj
import Theorems.hex_0b.hex_c3.Thm_PI_VolSemiDirect_W_Md_phi_mul
import Theorems.hex_05.hex_cd.Thm_PI_VolSemiDirect_W_sigma_invol
import Theorems.hex_8b.hex_02.Thm_PI_VolStabSW_sigma_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
namespace PI.VolSemiDirect.W.Md
theorem _root_.solution : HeisenbergCoordinates := by
  intro F E _ _ _ _ _ σ hCM M J hJ r P T _ hP
  have hσσ := sigma_invol hCM
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  obtain ⟨h1, -, -, -⟩ := Lc.tensor_adele_topology_holds F E
  refine ⟨coordHomeo hσσ hJ hP h2, fun n₀ n => phi_mul hσσ hJ hP h2 n₀ n, fun h hh n n' hn => ?_⟩
  obtain ⟨e1, e2⟩ := phi_conj hσσ hJ hP h2 hh n n' hn
  exact ⟨fun a => congrFun e1 a, Subtype.ext e2⟩
end PI.VolSemiDirect.W.Md
