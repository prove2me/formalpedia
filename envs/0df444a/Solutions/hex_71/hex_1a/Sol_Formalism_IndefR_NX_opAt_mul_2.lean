-- Prove2me | solution 2 for Formalism.IndefR.NX.opAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T13:59:25.439638+00:00
-- url     : https://prove2.me/submissions/2888599c-c521-4eb9-b028-1ce263ffdf49

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_86.hex_93.Thm_Formalism_IndefR_NX_opAt_eq_hAct
import Theorems.hex_7c.hex_8d.Thm_Formalism_IndefR_NX_resAt_opAt
import Theorems.hex_6c.hex_72.Thm_Formalism_IndefR_NX_resAt_mem
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_16.hex_8c.Thm_Formalism_UG_Final_HeckeActMul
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
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
namespace Formalism.IndefR.NX
theorem _root_.solution {ι : H →* G} {KH : Subgroup H} (hK : IsCommensurated KH) {f₁ f₂ : H → k}
    (hf₁ : f₁ ∈ Hecke k KH) (hf₂ : f₂ ∈ Hecke k KH) {φ : G → W} (hφ : RightInv (ι '' (KH : Set H)) φ) :
    opAt ι KH f₁ (opAt ι KH f₂ φ) = opAt ι KH (conv KH f₁ f₂) φ := by
  funext g
  rw [opAt_eq_hAct, resAt_opAt, opAt_eq_hAct]
  exact (congrFun (Formalism.UG.Final.HeckeActMul H ⊥ KH k W 1 hK f₁ hf₁ f₂ hf₂ (resAt ι φ g) (resAt_mem hφ g)) 1).symm
end Formalism.IndefR.NX
