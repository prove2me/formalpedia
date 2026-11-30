-- Prove2me | solution 1 for Formalism.MainNotions.N.K.TBa.crys_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:02:49.930616+00:00
-- url     : https://prove2.me/submissions/9dc287a4-9df9-471c-9f13-dee63f1be756

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_47.hex_00.Def_Formalism_AdmissibleDesigns_TensSubsingleton
import Theorems.hex_85.hex_05.Thm_Formalism_MainNotions_N_K_TBa_jump_of_mult
import Theorems.hex_2b.hex_7c.Thm_Formalism_MainNotions_N_K_TBa_mult_nonneg
import Theorems.hex_5d.hex_62.Thm_Formalism_MainNotions_N_K_TBa_mult_pos
import Theorems.hex_4d.hex_5b.Thm_Formalism_MainNotions_N_K_TBa_fd_of_crys
import Theorems.hex_7d.hex_a3.Thm_Formalism_MainNotions_N_K_TBa_crys_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [Algebra O LL]
variable {ι : Type} {k : ℕ} (Ms : ι → G →* Matrix (Fin k) (Fin k) LL)
  (hF : TruncatedSeriesCountingIdentities.FontaineAt PD LL O)
variable (hMc : ∀ x, Continuous (Ms x)) (hMs : ∀ x, IsCrys PD (matRep (Ms x)))
include hF hMc hMs
namespace Formalism.MainNotions.N.K.TBa
theorem _root_.solution (A : GRep G Qp LL O) {m : ℕ} (xs : Fin m → ι) (φ : A.V →ₗ[LL] (Fin m → Fin k → LL))
    (hφ : Function.Injective φ) (heq : ∀ g v, φ (A.ρ g v) = fun a => (Ms (xs a) g).mulVec (φ v a)) :
    IsCrys PD A.ρ ∧ ∀ τ a, IsJumpV PD A.ρ τ a → ∃ x, IsJumpV PD (matRep (Ms x)) τ a := by
  have hU : ∀ g, ∀ u ∈ LinearMap.range φ, (sumG (Qp := Qp) (O := O) Ms hMc xs).ρ g u ∈ LinearMap.range φ := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨A.ρ g v, by rw [heq]; rfl⟩
  have eqι : ∀ (g : G) (x : A.V), φ (A.ρ g x) = (sumG (Qp := Qp) (O := O) Ms hMc xs).ρ g (φ x) := fun g x => by rw [heq]; rfl
  have eqπ : ∀ (g : G) (x : Fin m → Fin k → LL), qmk (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ) ((sumG (Qp := Qp) (O := O) Ms hMc xs).ρ g x) =
      (quotG (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ) hU).ρ g (qmk _ _ x) := fun g x => rfl
  have hsurj : Function.Surjective (qmk (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ)) := Submodule.mkQ_surjective _
  have hrk : LinearMap.range φ = LinearMap.ker (qmk (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ)) :=
    (Submodule.ker_mkQ _).symm
  obtain ⟨hF1, -⟩ := hF.1 A (sumG (Qp := Qp) (O := O) Ms hMc xs) (quotG (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ) hU) φ
    (qmk _ _) eqι eqπ hφ hsurj hrk
  obtain ⟨hs1, hs2⟩ := crys_sum PD Ms hF hMc hMs m xs
  obtain ⟨hA, hA2, hmult⟩ := hF1 hs1
  refine ⟨hA, fun τ a hj => ?_⟩
  haveI : FiniteDimensional LL ↥(DdR PD A.ρ) := fd_of_crys PD hF A hA
  haveI : FiniteDimensional LL ↥(DdR PD (quotG (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ) hU).ρ) :=
    fd_of_crys PD hF _ hA2
  have hp := mult_pos PD A.ρ τ a hj
  have hn := mult_nonneg PD (quotG (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ) hU).ρ τ a
  have hm : multV PD (sumRep Ms xs) τ a =
      multV PD A.ρ τ a + multV PD (quotG (sumG (Qp := Qp) (O := O) Ms hMc xs) (LinearMap.range φ) hU).ρ τ a := hmult τ a
  exact hs2 τ a (jump_of_mult PD (sumRep Ms xs) τ a (by rw [hm]; omega))
end Formalism.MainNotions.N.K.TBa
