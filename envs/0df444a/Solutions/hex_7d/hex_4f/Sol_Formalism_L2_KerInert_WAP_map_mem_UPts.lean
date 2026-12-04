-- Prove2me | solution 1 for Formalism.L2.KerInert.WAP.map_mem_UPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:15:19.362562+00:00
-- url     : https://prove2.me/submissions/d9ca88d9-13a2-4006-84ab-0deb9c92ad4b

import Mathlib
import Definitions.hex_ac.hex_0e.Def_Formalism_PeriodIntegrals_UnimodGenus
import Definitions.hex_f2.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryApproxFin
import Definitions.hex_11.hex_a1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnitaryApproxFin
import Definitions.hex_99.hex_a8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWeak
import Definitions.hex_27.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntWAPlaces
import Theorems.hex_b8.hex_fb.Thm_Formalism_L2_KerInert_WAP_sigR_inclE
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_8f.hex_c1.Thm_PI_UnitaryApproxFinWork_sigR_inclE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain TensorProduct Matrix
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.WAP
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.KerInert.WAP
theorem _root_.solution {n : ℕ} (R : Type) [CommRing R] [Algebra (fixF E) R]
    (M : Matrix (Fin n) (Fin n) E) (h : M ∈ Matrix.unitaryGroup (Fin n) E) :
    Units.map (RingHom.mapMatrix (PI.UnitaryApproxDefs.inclE (F := fixF E) R)).toMonoidHom (glOf M h) ∈
      PI.UnitaryApproxDefs.UPts (sig E) (1 : Matrix (Fin n) (Fin n) E) R := by
  have key : PI.UnitaryApproxDefs.cT (PI.UnitaryApproxDefs.sigR (sig E) R) (M.map (PI.UnitaryApproxDefs.inclE (F := fixF E) R)) =
      (star M).map (PI.UnitaryApproxDefs.inclE (F := fixF E) R) := by
    ext i j
    show PI.UnitaryApproxDefs.sigR (sig E) R (PI.UnitaryApproxDefs.inclE (F := fixF E) R (M j i)) =
      PI.UnitaryApproxDefs.inclE (F := fixF E) R (star (M j i))
    exact sigR_inclE R (M j i)
  show PI.UnitaryApproxDefs.cT (PI.UnitaryApproxDefs.sigR (sig E) R) (M.map (PI.UnitaryApproxDefs.inclE (F := fixF E) R)) *
      (1 : Matrix (Fin n) (Fin n) E).map (PI.UnitaryApproxDefs.inclE (F := fixF E) R) *
        M.map (PI.UnitaryApproxDefs.inclE (F := fixF E) R) =
      (1 : Matrix (Fin n) (Fin n) E).map (PI.UnitaryApproxDefs.inclE (F := fixF E) R)
  rw [key, Matrix.map_one _ (map_zero _) (map_one _), mul_one, ← Matrix.map_mul,
    Matrix.mem_unitaryGroup_iff'.mp h, Matrix.map_one _ (map_zero _) (map_one _)]
end Formalism.L2.KerInert.WAP
