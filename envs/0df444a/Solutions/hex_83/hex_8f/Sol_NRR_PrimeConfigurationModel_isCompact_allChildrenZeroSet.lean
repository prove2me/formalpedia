-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.isCompact_allChildrenZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:32:34.13393+00:00
-- url     : https://prove2.me/submissions/0866e337-8619-4c6c-a978-a587094ed21e

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_12.hex_98.Thm_NRR_NiceMV_isClosed_allChildrenZeroSet
import Theorems.hex_57.hex_51.Thm_NRR_PrimeConfigurationModel_isClosed_allChildrenZeroSet


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    IsCompact (M.allChildrenZeroSet hA φ) :=
  (M.isClosed_allChildrenZeroSet hA φ).isCompact
end NRR.PrimeConfigurationModel
