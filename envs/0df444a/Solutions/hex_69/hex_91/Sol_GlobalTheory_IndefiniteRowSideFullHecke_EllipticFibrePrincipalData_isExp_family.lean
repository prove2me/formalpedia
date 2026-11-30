-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isExp_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:07:29.446239+00:00
-- url     : https://prove2.me/submissions/6e529a5f-9fac-425d-a2cd-2944d0312004

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Theorems.hex_34.hex_89.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EllipticFibrePrincipalData_isHolTo_slice
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
theorem _root_.solution {D : Datum H} {l : Level H} {Xo : Moduli D l} {σ : KA l →+* ℂ} {g : ℕ}
    {ty : Fin g → (E →+* ℂ)} (FU : FamilyUnif Xo σ ty) (i : Fin FU.n) {Pe : (FU.Di i).La →+ (Fin g → ℂ)}
    (hP : IsPeriod (FU.Di i) ty Pe) : IsExp Xo.univ.t (FU.u i Pe) (FU.Di i) ty Pe (FU.ex i Pe) where
  period := hP
  add := FU.ex_add i Pe hP
  onto := FU.ex_onto i Pe hP
  ker := FU.ex_ker i Pe hP
  lin := FU.ex_lin i Pe hP
  hol := isHolTo_slice (e := fun z => (FU.ex i Pe z).left) (FU.hol i 0 Set.univ (fun _ => Pe) isOpen_univ
      ⟨fun _ _ => hP, fun _ => differentiableOn_const _⟩).2
  diff := (FU.ex_diff i Pe hP).1
  diff_onto := (FU.ex_diff i Pe hP).2
  weil := FU.ex_weil i Pe hP
end GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
