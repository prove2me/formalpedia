-- Prove2me | solution 2 for Formalism.L2.G.Model.mem_tens_nabla
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T20:57:31.122498+00:00
-- url     : https://prove2.me/submissions/d6dfb1f9-6688-4034-b7aa-c427bba44632

import Definitions.hex_5b.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_PolynomialThetaProduct
import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Theorems.hex_9f.hex_b8.Thm_Formalism_L2_G_Model_mem_nablaLTw_letter
import Theorems.hex_7e.hex_88.Thm_Formalism_L2_G_Model_tens_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.L2.G.Model
theorem _root_.solution (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (m : ℕ) (hm : 1 ≤ m)
    (vec : S → Bool) (d : S → ℕ) (g : S → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf) (hg : ∀ s, IsUnit (g s).det)
    (x : MvPolynomial (S × (Fin (m + 1) × Fin (m + 1))) Kf) :
    x ∈ tensorLat O Kf (fun s => nablaLTw O Kf m (letterWt m (d s) (vec s)) (g s)) ↔
      ∃ F ∈ Pol O (m + 1) d, x = Th0 Kf m vec (Lin (fun s => Aa (vec s) (g s)⁻¹) (map (algebraMap O Kf) F)) :=
  tens_iff O Kf m vec d _ _ (fun s x => mem_nablaLTw_letter O Kf m hm (d s) (vec s) (g s) (hg s) x) x
end Formalism.L2.G.Model
