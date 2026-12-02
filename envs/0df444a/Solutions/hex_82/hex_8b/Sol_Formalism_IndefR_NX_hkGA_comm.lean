-- Prove2me | solution 1 for Formalism.IndefR.NX.hkGA_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:10:18.169418+00:00
-- url     : https://prove2.me/submissions/3f7042c4-7e6e-4e66-8188-06a13b055066

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_59.hex_01.Thm_Formalism_IndefR_NX_opAt_comm_diff
import Theorems.hex_f3.hex_9b.Thm_Formalism_IndefR_NX_Kv_comm
import Theorems.hex_18.hex_e4.Thm_Formalism_IndefR_NX_opAt_comm_GL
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
namespace Formalism.IndefR.NX
theorem _root_.solution {V : HSp D} {K : Set (GA D V)} (S : SplitEmb V K) {v v' : HeightOneSpectrum (𝓞 D.host.F)}
    {f : GL (Fin V.rank) (v.adicCompletion D.host.F) → ℂ} {f' : GL (Fin V.rank) (v'.adicCompletion D.host.F) → ℂ}
    (hf : f ∈ Hecke ℂ (Kv v V.rank)) (hf' : f' ∈ Hecke ℂ (Kv v' V.rank)) {φ : GA D V → ℂ} (hφ : RightInv K φ) :
    hkGA S v f (hkGA S v' f' φ) = hkGA S v' f' (hkGA S v f φ) := by
  rcases eq_or_ne v v' with rfl | h
  · exact opAt_comm_GL (S.emb v) hf hf' fun g s ⟨a, ha, e⟩ => e ▸ hφ g _ (S.emb_K v a ha)
  · exact opAt_comm_diff (Kv_comm v V.rank) (Kv_comm v' V.rank) hf hf' (S.emb_comm v v' h) φ
end Formalism.IndefR.NX
