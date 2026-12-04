-- Prove2me | solution 1 for GlobalTheory.DatumLaw.phiM_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:53.985586+00:00
-- url     : https://prove2.me/submissions/097456a4-20bd-4d02-9a7b-0b1f04373d33

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_e4.hex_b4.Thm_GlobalTheory_DatumLaw_SuppG_source
import Theorems.hex_17.hex_02.Thm_GlobalTheory_DatumLaw_entB_comp
import Theorems.hex_78.hex_6a.Thm_GlobalTheory_DatumLaw_entB_det
import Theorems.hex_91.hex_b5.Thm_GlobalTheory_DatumLaw_ite_law
import Theorems.hex_98.hex_11.Thm_GlobalTheory_DatumLaw_comp_inv
import Theorems.hex_41.hex_74.Thm_GlobalTheory_LastSteps_isUnit_det_of_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
  {k₀ k₁ rS r t i c' n' c n : ℕ}
namespace GlobalTheory.DatumLaw
theorem _root_.solution (hk : k₀ ≤ n') (hr : k₁ + rS ≤ r) (ha : n' + c' = r + i * t) (hb : r + i * t ≤ n + c)
    (J : Subgroup (Sp E (n' + c') ≃ₗ[E] Sp E (n' + c'))) (hJ : J ≤ stabL E _ (lamY P (qOf P) n' c' fun i => i + 1))
    (hL : ∀ g ∈ J, LevG P k₁ rS r t (n' + c') (entB (qOf P) k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) g.toLinearMap))
    {g : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hg : g ∈ J) (x : HomE E (n' + c') (n + c)) :
    PhiM ψ χ k₀ k₁ rS r t i c' n' c n (x ∘ₗ g.toLinearMap) * unitV (χ i) ((LinearEquiv.det g : Eˣ) : E) =
      lamGvS ψ χ k₁ r t i (entB (qOf P) k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) g.toLinearMap) *
        PhiM ψ χ k₀ k₁ rS r t i c' n' c n x := by
  refine ite_law J (fun g (x : HomE E (n' + c') (n + c)) => x ∘ₗ g.toLinearMap) comp_inv
    (fun x => SuppG P k₁ rS r t (n + c) (r + i * t) (entB (qOf P) k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x))
    (fun x => valG ψ χ k₁ r t i (entB (qOf P) k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x))
    (fun g => unitV (χ i) ((LinearEquiv.det g : Eˣ) : E))
    (fun g => lamGvS ψ χ k₁ r t i (entB (qOf P) k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) g.toLinearMap))
    (fun g hg x hx => ?_) hg x
  have hu := LastSteps.isUnit_det_of_stab (hJ hg)
  have hm := entB_comp (P := P) (c := c) (n := n) (c'' := c') (n'' := n') hk (fun i => i + 1) (fun i => i + 1)
    (fun i => i + 1) x g.toLinearMap
  have hl := hL g hg
  rw [entB_det (P := P) hk (fun i => i + 1)] at hu ⊢
  generalize entB (qOf P) k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) g.toLinearMap = B at *
  generalize entB (qOf P) k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (x ∘ₗ g.toLinearMap) = C at *
  generalize entB (qOf P) k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x = A at *
  rw [ha] at hu hm hl ⊢
  exact SuppG.source ψ χ hr hb hm hx hl hu
end GlobalTheory.DatumLaw
