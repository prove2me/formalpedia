-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.split_conj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:56.711425+00:00
-- url     : https://prove2.me/submissions/eb0c5d2e-3a46-4c70-9b01-0f9c4842ee4a

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Theorems.hex_1c.hex_ae.Thm_Formalism_MainNotions_BridgeRowsGenus_natCast_repr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (T : ℕ) (hT : T.Prime) (hsp : Formalism.MainNotions.S.SplitsCompl E T)
    (p : Ideal (𝓞 E)) (hp : p.IsMaximal) (hTp : ((T : ℕ) : 𝓞 E) ∈ p) : conjIdeal (K := E) p ≠ p := by
  intro hconj
  have hu : IsCMUnram E := hc.cmUnram
  unfold IsCMUnram at hu
  obtain ⟨_, _, h3⟩ := hu
  obtain ⟨θ, t, hθt, hnot⟩ := h3 p hp
  apply hnot
  obtain ⟨n, hn⟩ := natCast_repr p T hT (hsp p hp hTp).1 θ
  let σ : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom (starRingEnd E)
  have hσ : ∀ s : 𝓞 E, algebraMap (𝓞 E) E (σ s) = star (algebraMap (𝓞 E) E s) := fun s => rfl
  have hσp : ∀ s ∈ p, σ s ∈ p := by
    intro s hs
    rw [← hconj]
    unfold conjIdeal
    exact Ideal.subset_span ⟨s, hs, hσ s⟩
  have hσθ : σ θ = t := by
    apply IsFractionRing.injective (𝓞 E) E
    rw [hσ, hθt]
  have h2 : σ (θ - (n : 𝓞 E)) ∈ p := hσp _ hn
  rw [map_sub, map_natCast, hσθ] at h2
  have e : θ - t = (θ - (n : 𝓞 E)) - (t - (n : 𝓞 E)) := by ring
  rw [e]
  exact p.sub_mem hn h2
end Formalism.MainNotions.BridgeRowsGenus
