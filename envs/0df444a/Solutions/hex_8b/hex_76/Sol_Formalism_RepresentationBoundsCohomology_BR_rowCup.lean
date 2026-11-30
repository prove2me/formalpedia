-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.rowCup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:38:23.244832+00:00
-- url     : https://prove2.me/submissions/6fdaaf9e-626d-4a17-b6e8-25abff4baa8d

import Definitions.hex_cd.hex_60.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_LengthMapQuotLe
import Definitions.hex_a2.hex_d8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CupKillAdm
import Definitions.hex_3a.hex_61.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_KeyMul
import Theorems.hex_e5.hex_a9.Thm_Formalism_RepresentationBoundsCohomology_BR_key_mul
import Theorems.hex_a4.hex_b6.Thm_Formalism_NG_cupKillAdm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatRowCup := by
  intro O _ _ _ A T' G _ _ _ _ _ M _ _ _ _ _ r χ E e₁ δ ι _ D j Kc k0 Dw ε T₁ T₂ _ _ _ _ ρ₁ ρ₂
    inc π γ lam C₁ CN2 CN CA CP hinc hπ hγ hc2 hc1 hCP hH2 φ a ha hCa
  let Y := Ymod r χ E
  let ρY : Representation O Dw Y := resRep (uRep O (M := Y) r χ) Dw
  let ρA : Representation O Dw A := resRep (uRep O (M := A) r χ) Dw
  let ρM : Representation O Dw M := resRep (uRep O (M := M) r χ) Dw
  let β : T₁ →ₗ[O] Y →ₗ[O] Y := LinearMap.mk₂ O (fun b y => inc b • y)
    (fun b b' y => by rw [map_add, add_smul]) (fun c b y => by rw [map_smul, smul_assoc])
    (fun b y y' => smul_add _ _ _) (fun c b y => smul_comm _ _ _)
  let β' : T₁ →ₗ[O] A →ₗ[O] A := LinearMap.mk₂ O (fun b y => inc b • y)
    (fun b b' y => by rw [map_add, add_smul]) (fun c b y => by rw [map_smul, smul_assoc])
    (fun b y y' => smul_add _ _ _) (fun c b y => smul_comm _ _ _)
  let jm : Y →ₗ[O] A := Y.subtype.restrictScalars O
  let φ' : Y →ₗ[O] M := psiY r χ E e₁ δ D j Kc k0 φ
  have hφ' : ∀ (x : A) (y : Y), φ' (x • y) = x • φ' y := fun x y => map_smul
      (φ ∘ₗ (Submodule.mkQ _) ∘ₗ (LinearMap.inl A (Ymod r χ E) _)) x y
  exact cupKillAdm O Dw T₁ Y A Y A T₂ M (KO O) ρ₁ ρY ρA (twRep ε Y) (twRep ε A) ρ₂ ρM
    (twRep ε (KO O)) β β' γ jm jm π φ' (lam ∘ₗ φ') CN2 CN CA CP
    (fun g b y => Subtype.ext (by
      show inc (ρ₁ g b) * (uElt r χ (g : G) * (y : A)) = ((ε g : Oˣ) : O) • (inc b * (y : A))
      rw [hinc, key_mul]))
    (fun g b y => by
      show inc (ρ₁ g b) * (uElt r χ (g : G) * y) = ((ε g : Oˣ) : O) • (inc b * y)
      rw [hinc, key_mul])
    (fun g y => rfl) (fun g y => rfl) hπ (fun g y => hφ' _ y)
    (fun g y => by
      show (lam ∘ₗ φ') (((ε g : Oˣ) : O) • y) = ((ε g : Oˣ) : O) • (lam ∘ₗ φ') y
      rw [map_smul])
    (fun m n => rfl)
    (fun m n => by
      show γ (π m) (φ' n) = lam (φ' (inc m • n))
      rw [hγ, hφ'])
    (fun f hf => hCP _ f hf) hH2 a (fun h => yY r χ E (h : G)) E ha
    (fun g h => Subtype.ext (ycoc_mul r χ E (g : G) (h : G)))
    (fun g => by
      show ycoc r χ E (g : G) = uElt r χ (g : G) * E - E
      unfold ycoc uElt
      rw [sub_mul, one_mul])
    (hc2 a hCa) (hc1 a hCa)
end Formalism.RepresentationBoundsCohomology.BR
