-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.Stab.mem_latHat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:33:35.525625+00:00
-- url     : https://prove2.me/submissions/b50d1806-ee43-46ff-ab92-0e277bff06ea

import Definitions.hex_c4.hex_06.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsHaarOfIsCompact
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_63.hex_ea.Def_Development_WeilBound_ThetaLifts_TowerModels_StabCpt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Stab
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] ae_ring ae_t2 ae_smul
namespace PositivityTheory.ThKG.Tow.Stab
theorem _root_.solution (X : Spc F E n) {a : AF F} (ha : a ∈ intF F) {y : Fin n → E} (hy : y ∈ X.L) :
    a • incV F y ∈ latHat X :=
  AddSubgroup.subset_closure ⟨a, ha.1, ha.2, y, hy, rfl⟩
end PositivityTheory.ThKG.Tow.Stab
