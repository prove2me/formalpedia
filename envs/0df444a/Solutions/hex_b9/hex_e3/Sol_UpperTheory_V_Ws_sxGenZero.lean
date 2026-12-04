-- Prove2me | solution 1 for UpperTheory.V.Ws.sxGenZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:21:15.024486+00:00
-- url     : https://prove2.me/submissions/12ea4770-18ca-4209-9b35-49edd2e37791

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_ac.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_EqMono
import Definitions.hex_a8.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_SxZMono
import Definitions.hex_ad.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_SxExtGr0
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_GenZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_af.hex_60.Thm_UpperTheory_V_Ws_sxEqMono
import Theorems.hex_2b.hex_77.Thm_UpperTheory_V_Ws_sxExtGr0
import Theorems.hex_bd.hex_c6.Thm_UpperTheory_V_Ws_sxZMono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {O Γ : Type} [CommRing O] [Group Γ] [TopologicalSpace Γ] {Φ : Fr O Γ} {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] {a : O →+* Λ} {R : Type} [CommRing R] [Algebra Λ R] [IsCO Λ R] {D : RD Φ R} {W : WPres Λ (ℤ × ℤ) R} [IsCO Λ (W.gr 0)], Φ.Ok ((residue Λ).comp a) → Φ.Near a 0 D → D.Graded W → ∀ (D' : RD Φ W.A), D'.map (W.A.val : W.A →+* R) = D → ∀ cp : Γ → (W.gr 0)[X], (∀ g, (cp g).map (algebraMap (W.gr 0) W.A) = (D'.r g).charpoly) → ∀ ψ : ∀ v, Fin 4 → Φ.Gv v → W.gr 0, (∀ v i s, algebraMap (W.gr 0) W.A (ψ v i s) = D'.ψ v i s) → ∀ (R' : Type) [CommRing R'] [Algebra Λ R'] [IsCO Λ R'] (f f' : W.gr 0 →ₐ[Λ] R'), (∀ g n, f ((cp g).coeff n) = f' ((cp g).coeff n)) → (∀ v i s, f (ψ v i s) = f' (ψ v i s)) → f = f' := by
  intro O Γ _ _ _ Φ Λ _ _ _ _ a R _ _ _ D W _ hok hnear hgr D' hD cp hcp ψ hψ R' _ _ _ f f' h1 h2
  let φ : W.gr 0 →ₐ[Λ] R := W.A.val.comp { algebraMap (W.gr 0) W.A with commutes' := fun _ => rfl }
  let E : Subalgebra Λ R := (AlgHom.equalizer f f').map φ
  have hE : ∀ x : R, x ∈ E ↔ ∃ b : W.gr 0, ((b : W.A) : R) = x ∧ f b = f' b := fun x =>
    ⟨fun ⟨b, hb, e⟩ => ⟨b, e, hb⟩, fun ⟨b, e, hb⟩ => ⟨b, hb, e⟩⟩
  refine sxExtGr0 W hgr.max R' f f' fun b n hn hb => ?_
  have hz := sxZMono E hgr (fun x hx => (hE x).2 (sxEqMono hok hnear hgr D' hD cp hcp R' f f' h1 x hx))
    (fun v i s => (hE _).2 ⟨ψ v i s, ?_, h2 v i s⟩) n hn
  · obtain ⟨b', e, hb'⟩ := (hE _).1 hz
    have : b' = b := Subtype.ext (Subtype.ext (e.trans hb.symm))
    exact this ▸ hb'
  · have e : ((ψ v i s : W.gr 0) : W.A) = D'.ψ v i s := hψ v i s
    rw [e, ← hD]
    rfl
end UpperTheory.V.Ws
