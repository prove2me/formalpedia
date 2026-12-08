-- Prove2me | solution 3 for Formalism.L2.JoinChr.locU_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:42.510548+00:00
-- url     : https://prove2.me/submissions/69331607-e63f-4a53-ba75-7f259ab63c6d

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.JoinChr
open Formalism.L2.Theta
variable (D : D7)
variable {D}
theorem solution {e : AE D} (he : e * e = e) (k : D.host.Eˣ) : ((locU he k : (AE D)ˣ) : AE D) = locE D e k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold locE; first | rfl | simp_all | ring | omega | grind | aesop)
