-- Prove2me | solution 1 for Formalism.L2.G.Model.applyWord_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:55.850741+00:00
-- url     : https://prove2.me/submissions/bfea7b6b-7dfd-4dbb-89d4-d885ac0f6d55

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_fc.hex_4f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LEhwLemmas
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Theorems.hex_13.hex_0b.Thm_Formalism_L2_G_Model_rowDiv_hom
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d6.hex_7d.Thm_Formalism_GradedWeylDivisibility_lpMinor_rowHom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
namespace Formalism.L2.G.Model
theorem _root_.solution (R : Type) [CommRing R] {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν)
    (wd : List (Fin r × Fin r × ℕ)) : ∃ μ, IsWeightedHomogeneous (rowW r n) (applyWord R wd (hw R hn ν)) μ := by
  have hwhom : ∃ μ0, IsWeightedHomogeneous (rowW r n) (hw R hn ν) μ0 :=
    ⟨_, IsWeightedHomogeneous.prod _ _ _ fun s _ => (lpMinor_rowHom R (s.val + 1) _ _).pow _⟩
  induction wd with
  | nil => exact hwhom
  | cons x wd ih =>
    obtain ⟨μ, hμ⟩ := ih
    exact rowDiv_hom R x.1 x.2.1 x.2.2 μ _ hμ
end Formalism.L2.G.Model
