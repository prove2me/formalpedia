-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.St.fin_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:52:58.754747+00:00
-- url     : https://prove2.me/submissions/a2d76507-9863-4b06-abf5-c309a591b1a2

import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Theorems.hex_3c.hex_15.Thm_PositivityTheory_ThKG_Tow_Stab_fin_bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] ae_ring ae_t2 ae_smul
theorem _root_.solution (X : Spc F E n) (hX : X.L.IsLattice E) (i j : Fin n) :
    ∃ C : Set (AE F E), IsCompact C ∧ ∀ M : Matrix (Fin n) (Fin n) (AE F E),
      (∀ y ∈ latHat X, M *ᵥ y ∈ latHat X) → eF F • M i j ∈ C := by
  first
  | exact (PositivityTheory.ThKG.Tow.Stab.fin_bound X hX i j)
  | (intros; exact (PositivityTheory.ThKG.Tow.Stab.fin_bound X hX i j))
  | (apply PositivityTheory.ThKG.Tow.Stab.fin_bound <;> first | assumption | infer_instance)
