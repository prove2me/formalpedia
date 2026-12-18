-- Prove2me | solution 1 for GlobalTheory.ChainPts.IsExtA.of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:37.641923+00:00
-- url     : https://prove2.me/submissions/b3c53e05-a566-46ef-ba01-13588f410fd2

import Mathlib
import Definitions.hex_4c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatHalfSt
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory GlobalTheory.ChainPts
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [CharZero O]
  [CharP (ResidueField O) p] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
namespace GlobalTheory.ChainPts
namespace IsExtA
theorem _root_.solution {F₁ F₂ F₃ G₁ G₂ G₃ : AM B Λ} (h : IsExtA F₁ F₂ F₃) (e₁ : F₁ ≅ G₁) (e₂ : F₂ ≅ G₂)
    (e₃ : F₃ ≅ G₃) : IsExtA G₁ G₂ G₃ := by
  obtain ⟨T, hT, ⟨i₁⟩, ⟨i₂⟩, ⟨i₃⟩⟩ := h
  exact ⟨T, hT, ⟨i₁ ≪≫ e₁⟩, ⟨i₂ ≪≫ e₂⟩, ⟨i₃ ≪≫ e₃⟩⟩
end IsExtA
end GlobalTheory.ChainPts
