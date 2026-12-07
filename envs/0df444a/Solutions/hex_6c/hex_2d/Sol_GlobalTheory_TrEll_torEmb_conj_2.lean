-- Prove2me | solution 2 for GlobalTheory.TrEll.torEmb_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:25.839284+00:00
-- url     : https://prove2.me/submissions/dceae240-263d-4918-8f19-405906eb559d

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_5c.hex_4d.Thm_GlobalTheory_TrEll_mulMat_intertwine
import Theorems.hex_9c.hex_c4.Thm_GlobalTheory_TrEll_ha_mat_torEmb
import Theorems.hex_62.hex_e9.Thm_GlobalTheory_TrEll_ha_conj_of_intertwine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.TrEll
theorem _root_.solution {x x' : k ⊗[F] Fld P} {φ φ' : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (h : IsIsom P k J x φ) (h' : IsIsom P k J x' φ') (g : HA k σ J) (c : k ⊗[F] Fld P)
    (hc : ∀ y, ((HA.mat k σ J g : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)) *ᵥ φ y = φ' (c * y))
    (t : Tor P k) : torEmb h' t = g * torEmb h t * g⁻¹ := by
  apply ha_conj_of_intertwine
  rw [ha_mat_torEmb, ha_mat_torEmb]
  exact mulMat_intertwine _ c hc _
end GlobalTheory.TrEll
