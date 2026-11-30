-- Prove2me | solution 1 for GlobalTheory.LFun.IsSplitChart.exists_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:50:52.68316+00:00
-- url     : https://prove2.me/submissions/87f99f65-c740-4086-895a-1446288c7a69

import Mathlib
import Definitions.hex_8c.hex_de.Def_Formalism_SatakeDualWeyl_StatementG
import Definitions.hex_f2.hex_4f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedLocW
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Theorems.hex_e0.hex_fd.Thm_GlobalTheory_LFun_IsFrameAt_inv_mul_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L}
namespace GlobalTheory.LFun
namespace IsSplitChart
theorem _root_.solution {h : w.under (𝓞 F) = v} {e e' : GLoc σ J v ≃* GL (Fin n) (w.adicCompletion E)}
    (he : IsSplitChart σ J L h e) (he' : IsSplitChart σ J L h e') : ∃ k ∈ KGL w n, ∀ g, e' g = k⁻¹ * e g * k := by
  obtain ⟨⟨a, ha, e1⟩, -⟩ := he
  obtain ⟨⟨b, hb, e2⟩, -⟩ := he'
  exact ⟨_, ha.inv_mul_mem hb, fun g => by rw [e1, e2]; group⟩
end IsSplitChart
end GlobalTheory.LFun
