-- Prove2me | solution 1 for Formalism.IndefR.NX.hecke_commute_of_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:12:08.752645+00:00
-- url     : https://prove2.me/submissions/e1160b2a-f880-4cda-8088-b568aa828ff1

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_82.hex_8b.Thm_Formalism_IndefR_NX_hkGA_comm
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace Formalism.IndefR.NX
theorem _root_.solution {Y : NExp D.R D.host D.what₂ D.LL0 N X} (h : HkTie Y) : Formalism.MainNotions.LatticeVariant.HeckeOperatorsCommute Y := by
  intro i _ j b k k' P P' hk hk'
  obtain ⟨V, K, S, ev, vP, hf, hinj, hinv, -, hmem, htie⟩ := h i j b
  show Y.hkF i j b k P * Y.hkF i j b k' P' = Y.hkF i j b k' P' * Y.hkF i j b k P
  refine LinearMap.ext fun f => hinj ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, htie k P hk, htie k' P' hk', htie k' P' hk', htie k P hk]
  exact hkGA_comm S (hmem k P hk) (hmem k' P' hk') (hinv f)
end Formalism.IndefR.NX
