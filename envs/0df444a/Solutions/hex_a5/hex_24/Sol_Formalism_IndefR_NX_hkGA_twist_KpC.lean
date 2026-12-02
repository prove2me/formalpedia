-- Prove2me | solution 1 for Formalism.IndefR.NX.hkGA_twist_KpC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T14:04:35.646451+00:00
-- url     : https://prove2.me/submissions/533710f5-0804-4643-bdb7-729988397caa

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
import Theorems.hex_10.hex_1a.Thm_Formalism_IndefR_NX_opAt_twist_dosetInd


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
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.NX
theorem _root_.solution (hP : LevSplitP D) (V : HSp D) (N : ℕ) (T : Set (HeightOneSpectrum (𝓞 D.host.F)))
    (s : ∀ v ∈ T, SplitD D v) (hT : GoodAt V N T s) {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∈ T)
    {χ : GL (Fin V.rank) (v.adicCompletion D.host.F) →* ℂ} (hχ : ∀ κ ∈ Kv v V.rank, χ κ = 1)
    {α : GL (Fin V.rank) (v.adicCompletion D.host.F)} {R : Finset (GL (Fin V.rank) (v.adicCompletion D.host.F))}
    (hR : IsDCSys (Kv v V.rank) α R) {φ : GA D V → ℂ} (hφ : RightInv (Formalism.L2.NTheta.KpC V N) φ) (g : GA D V) :
    hkGA (splitEmbKpC hP V N T s hT) v (twist χ (dosetInd ℂ (Kv v V.rank) α)) φ g =
      χ α • ∑ γ ∈ R, φ (g * embV V (s v hv) γ) := by
  have he : (splitEmbKpC hP V N T s hT).emb v = embV V (s v hv) := embOn_mem V s hv
  unfold hkGA
  rw [he]
  exact opAt_twist_dosetInd hχ hR (fun g' x ⟨a, ha, e⟩ => e ▸ hφ g' _
    (by rw [← he]; exact (splitEmbKpC hP V N T s hT).emb_K v a ha)) g
end Formalism.IndefR.NX
