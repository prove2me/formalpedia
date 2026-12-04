-- Prove2me | solution 1 for GlobalTheory.TrueChars.exists_trueChars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:29:17.138066+00:00
-- url     : https://prove2.me/submissions/d44a0c78-a42b-4994-8150-c463fdeb2de3

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
import Theorems.hex_4e.hex_c5.Thm_GlobalTheory_TrueChars_unit_of_valuation
import Theorems.hex_d9.hex_07.Thm_GlobalTheory_TrueChars_trueChars_ok
import Theorems.hex_17.hex_fe.Thm_GlobalTheory_TrueChars_trueChars_weil
import Theorems.hex_bc.hex_41.Thm_GlobalTheory_TrueChars_trueChars_tied
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.TrueChars
theorem _root_.solution (X : Fields) (Pr : Primes X) (hX : X.Ok) (hPr : Pr.Ok) (m : ℕ) (σ₀ : X.K →+* ℂ)
    (e : Fin m → X.Tau → ℚ) (mu : Fin m → HChar X.E) (eta : HChar X.E) (heta : IsEtaT X σ₀ eta)
    (om : ∀ i : Fin 2, (ZMod (Pr.g i))ˣ →* ℂˣ) (hom : ∀ i, Function.Injective (om i))
    (hm : ∀ i, 4 * m < Pr.g i - 1)
    (hun : ∀ j, (mu j).IsUnitary) (htr : ∀ j, (mu j).TrivOn X.F)
    (hinf : ∀ j, (mu j).HasInfQ (X.embC σ₀) (fun τ => -e j τ))
    (hunr : ∀ (j : Fin m) (v : HeightOneSpectrum (𝓞 X.E)), (∀ i, ((Pr.g i : ℕ) : 𝓞 X.E) ∉ v.asIdeal) → (mu j).UnrAt v)
    (htame : ∀ j v, (mu j).TameAt v)
    (hatg : ∀ (j : Fin m) (i : Fin 2), ∀ w ∈ Pr.vG i, ∀ (a : ℕ) (ha : a.Coprime (Pr.g i)) (x : X.Eˣ),
      (x : X.E) = (a : X.E) → (mu j).locK w x = (om i (ZMod.unitOfCoprime a ha) ^ (2 * (j.1 + 1)))⁻¹)
    (hmuV : ∀ j, (mu j).ValuesIn 0 σ₀) (hetaV : eta.ValuesIn (1 / 2) σ₀)
    (hr : ∀ (i : Fin 2) (z : ℂ), z ^ (Pr.g i * (Pr.g i - 1)) = 1 → ∃ y, σ₀ y = z)
    (xi0 : X.E) (hK : xi0 ∈ X.Kq) (hxi : ∀ w ∈ Pr.vGs, w.valuation X.E xi0 = 1) :
    ∃ Ch : Chars X Pr m, Ch.Ok ∧ Ch.Tied σ₀ e mu eta ∧ Ch.WeilTied σ₀ xi0 :=
  ⟨trueChars hPr σ₀ hr om mu eta xi0,
    trueChars_ok hPr σ₀ hr om mu eta xi0 hX hom (fun i => by have := hm i; omega) hK
      fun w => unit_of_valuation w.1 (hxi w.1 w.2),
    trueChars_tied hPr σ₀ hr om mu eta xi0 e heta hun htr hinf hunr htame hatg hmuV hetaV,
    trueChars_weil hPr σ₀ hr om mu eta xi0⟩
end GlobalTheory.TrueChars
