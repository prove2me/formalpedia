-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardPath_basis_any_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:53:36.258139+00:00
-- url     : https://prove2.me/submissions/6b509ad9-62e8-4057-916a-b86bf820bf72

import Definitions.hex_64.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissiblePolynomialBasisProv
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Theorems.hex_e9.hex_f7.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_psiPath_basis
import Theorems.hex_40.hex_5b.Thm_Formalism_MainNotions_G_ColumnFamilies_iv_inj
import Theorems.hex_4f.hex_41.Thm_Formalism_MainNotions_G_ColumnFamilies_rename_Psi
import Theorems.hex_0d.hex_5e.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathFrom
import Theorems.hex_48.hex_d9.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathTo
import Theorems.hex_39.hex_c6.Thm_Formalism_MainNotions_G_ColumnFamilies_restPol
import Theorems.hex_6b.hex_f1.Thm_Formalism_MainNotions_G_ColumnFamilies_restPsi
import Theorems.hex_fd.hex_64.Thm_Formalism_MainNotions_G_ColumnFamilies_restStd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (R : Type) [CommRing R] (N n : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    LinearIndependent R (fun x : {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} =>
      Psi R x.1.1.mu x.1.2) ∧
    Submodule.span R {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi R P.mu I} =
      Pol R n B := by
  have hT := restPathTo
  have hF := restPathFrom
  have hS := restStd
  have hP := restPsi
  have hPol := restPol
  obtain ⟨hLI, hSp⟩ := Formalism.InvariantFactorPaths.GelfandTsetlinBases.Top.psiPath_basis n N (isV LL) (Bn B) R
  have hinj : Function.Injective
      (rename (iv N n) : MvPolynomial (Fin N × Fin n) R →ₐ[R] MvPolynomial (ℕ × Fin n) R).toLinearMap :=
    rename_injective _ (iv_inj N n)
  have hfun : (fun x : WIdx n N LL B =>
      (rename (iv N n) : MvPolynomial (Fin N × Fin n) R →ₐ[R] MvPolynomial (ℕ × Fin n) R).toLinearMap
        (Psi R x.1.1.mu x.1.2)) =
      (fun y : Formalism.InvariantFactorPaths.GelfandTsetlinBases.PathIdx n N (isV LL) (Bn B) => Formalism.InvariantFactorPaths.GelfandTsetlinBases.psiPath R (isV LL) y.1.1 N y.1.2) ∘
        (e17 hT hF hS n N LL B) := by
    funext x
    exact rename_Psi hT hF hS hP R x
  constructor
  · have h1 := hLI.comp (e17 hT hF hS n N LL B) (e17 hT hF hS n N LL B).injective
    rw [← hfun] at h1
    exact LinearIndependent.of_comp _ h1
  · apply Submodule.map_injective_of_injective hinj
    rw [hPol R n N B, ← hSp, Submodule.map_span]
    congr 1
    ext G
    constructor
    · rintro ⟨_, ⟨P, I, hI, rfl⟩, rfl⟩
      exact ⟨e17 hT hF hS n N LL B ⟨(P, I), hI⟩, (congrFun hfun ⟨(P, I), hI⟩).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (e17 hT hF hS n N LL B).surjective y
      exact ⟨Psi R x.1.1.mu x.1.2, ⟨x.1.1, x.1.2, x.2, rfl⟩, congrFun hfun x⟩
end Formalism.MainNotions.G.ColumnFamilies
