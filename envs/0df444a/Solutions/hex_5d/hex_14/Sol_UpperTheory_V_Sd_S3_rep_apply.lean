-- Prove2me | solution 1 for UpperTheory.V.Sd.S3.rep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T14:06:43.441249+00:00
-- url     : https://prove2.me/submissions/9e76b5a9-b56e-485a-b56d-2a46ad3fe787

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_c8.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_AdjointLowWeight_SymmetricCubeSymplecticSimilitude
import Theorems.hex_a8.hex_ad.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M2
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.S3
variable {R R' : Type} [CommRing R] [CommRing R']
variable {u : R} (hu : 3 * u = 1)
include hu
namespace UpperTheory.V.Sd.S3
theorem _root_.solution {Γ : Type} [Group Γ] (δ : Γ →* Rˣ) (ρ : Γ →* M2 R) (g : Γ) : rep hu δ ρ g = (δ g : R) • s3 u (ρ g) := rfl
end UpperTheory.V.Sd.S3
