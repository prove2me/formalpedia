-- Prove2me | solution 1 for Formalism.L2.G.Model.la_tw_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:18:26.642424+00:00
-- url     : https://prove2.me/submissions/6b2296eb-3362-4c46-b82e-4c3af2cb455b

import Definitions.hex_cd.hex_53.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MemNablaLTwLetter
import Definitions.hex_86.hex_c1.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_MatQTwDet
import Definitions.hex_e6.hex_45.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_EdgeLatOfG
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LaTwTranspose
import Theorems.hex_29.hex_4f.Thm_Formalism_L2_G_Model_la_tw_mul
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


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
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
  {S : Type} [Fintype S] [DecidableEq S]
variable [Fact p.Prime]
namespace Formalism.L2.G.Model
theorem _root_.solution {k : ℕ} (s : ℕ) (A : Matrix (Fin k) (Fin k) Qq) (hA : IsUnit A.det) :
    la_tw ι σ s A⁻¹ = (la_tw ι σ s A)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← la_tw_mul, Matrix.mul_nonsing_inv _ hA]
  unfold la_tw
  exact map_one _
end Formalism.L2.G.Model
