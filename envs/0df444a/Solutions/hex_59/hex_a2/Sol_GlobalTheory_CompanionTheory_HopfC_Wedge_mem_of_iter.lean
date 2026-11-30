-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HopfC.Wedge.mem_of_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:09:47.92713+00:00
-- url     : https://prove2.me/submissions/5ce7e981-8ded-4026-9092-d2ddfcdbf0af

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
import Theorems.hex_6f.hex_85.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_iter_eq
import Theorems.hex_04.hex_66.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_M_mono
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_L_mem
import Theorems.hex_17.hex_d6.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_D_mem
import Theorems.hex_ee.hex_43.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_coord_self
import Theorems.hex_48.hex_fe.Thm_GlobalTheory_CompanionTheory_HopfC_Wedge_coord_ne
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R : Type} [CommRing R] {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  {L : ∀ n, H 1 →ₗ[R] H n →ₗ[R] H (n + 1)}
  {D : ∀ n, Module.Dual R (H 1) → H (n + 1) →ₗ[R] H n} {τ : ∀ n, H n →ₗ[R] H n}
  {g : ℕ}
namespace GlobalTheory.CompanionTheory.HopfC.Wedge
theorem _root_.solution
    (hD : ∀ n l x z, D (n + 1) l (L (n + 1) x z) = l x • τ (n + 1) z - L n x (D n l z))
    (hτ : ∀ n x z, τ (n + 2) (L (n + 1) x z) = L (n + 1) x (τ (n + 1) z))
    (b : Module.Basis (Fin g) R (H 1)) {y : H 2} (hy : τ 2 y = y)
    (s : List (Fin g)) (hs : s.Nodup) (T : Set (Fin g)) (hT : ∀ i ∈ s, i ∉ T)
    (h : iter L y (s.map b) ∈ M L b T ((s.map b).length + 1)) : y ∈ M L b Set.univ 1 := by
  have key : ∀ s : List (Fin g), s.Nodup → ∀ T : Set (Fin g), (∀ i ∈ s, i ∉ T) →
      GlobalTheory.CompanionTheory.HopfC.Wedge.iter L y (s.map b) ∈ GlobalTheory.CompanionTheory.HopfC.Wedge.M L b T ((s.map b).length + 1) →
        y ∈ GlobalTheory.CompanionTheory.HopfC.Wedge.M L b Set.univ 1 := by
    intro s
    induction s with
    | nil =>
      intro _ T _ h
      exact GlobalTheory.CompanionTheory.HopfC.Wedge.M_mono b (Set.subset_univ T) 1 h
    | cons i s ih =>
      intro hs T hT h
      rw [List.nodup_cons] at hs
      have hiT : i ∉ T := hT i (by simp)
      have hl : ∀ j ∈ T, b.coord i (b j) = 0 := fun j hj =>
        GlobalTheory.CompanionTheory.HopfC.Wedge.coord_ne b fun hij => hiT (by rw [hij]; exact hj)
      have hw : GlobalTheory.CompanionTheory.HopfC.Wedge.iter L y (b i :: s.map b) ∈
          GlobalTheory.CompanionTheory.HopfC.Wedge.M L b T ((s.map b).length + 1 + 1) := h
      have h1 := GlobalTheory.CompanionTheory.HopfC.Wedge.D_mem hD b hl ((s.map b).length + 1) hw
      have h2 := GlobalTheory.CompanionTheory.HopfC.Wedge.iter_eq hD hτ hy (s.map b)
        (GlobalTheory.CompanionTheory.HopfC.Wedge.coord_self b i)
      refine ih hs.2 (insert i T) ?_ ?_
      · intro j hj hjT
        rcases Set.mem_insert_iff.mp hjT with rfl | hjT
        · exact hs.1 hj
        · exact hT j (by simp [hj]) hjT
      · rw [h2]
        exact add_mem (GlobalTheory.CompanionTheory.HopfC.Wedge.M_mono b (Set.subset_insert i T) _ h1)
          (GlobalTheory.CompanionTheory.HopfC.Wedge.L_mem b (Set.mem_insert i T) _ _)
  exact key s hs T hT h
end GlobalTheory.CompanionTheory.HopfC.Wedge
