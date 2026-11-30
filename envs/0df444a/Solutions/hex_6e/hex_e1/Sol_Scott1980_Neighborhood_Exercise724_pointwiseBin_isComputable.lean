-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.pointwiseBin_isComputable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:36:50.67535+00:00
-- url     : https://prove2.me/submissions/86c62bf3-e2c5-4827-95b7-3399dde1efe6

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_97.hex_65.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_ddaaf9f62698
import Theorems.hex_f2.hex_ea.Thm_P2M_Scott1980_Neighborhood_proj__isComputable_fdd94376844f
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_ae.hex_06.Thm_Scott1980_Neighborhood_comp_isComputable
import Theorems.hex_12.hex_85.Thm_Scott1980_Neighborhood_curry_isComputable
import Theorems.hex_43.hex_ef.Thm_Scott1980_Neighborhood_evalMap_isComputable
import Theorems.hex_29.hex_26.Thm_Scott1980_Neighborhood_paired_isComputable


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution {V₀ : NeighborhoodSystem β} {V₁ : NeighborhoodSystem γ}
    {V₂ : NeighborhoodSystem δ} {P₀ : ComputablePresentation V₀} {P₁ : ComputablePresentation V₁}
    {P₂ : ComputablePresentation V₂} (d₀ : LFunData P₀) (d₁ : LFunData P₁) (d₂ : LFunData P₂)
    {h : ApproximableMap (prod V₀ V₁) V₂} (hh : IsComputableMap (prodPresentation P₀ P₁) P₂ h) :
    IsComputableMap (prodPresentation d₀.pres d₁.pres) d₂.pres (pointwiseBin h) := by
  have hπAB : IsComputableMap (prodPresentation (prodPresentation d₀.pres d₁.pres) Lpres)
      (prodPresentation d₀.pres d₁.pres) (proj₀ (prod (funSpace L V₀) (funSpace L V₁)) L) :=
    proj₀_isComputable (prodPresentation d₀.pres d₁.pres) Lpres
  have hπL : IsComputableMap (prodPresentation (prodPresentation d₀.pres d₁.pres) Lpres) Lpres
      (proj₁ (prod (funSpace L V₀) (funSpace L V₁)) L) :=
    proj₁_isComputable (prodPresentation d₀.pres d₁.pres) Lpres
  have hp0 : IsComputableMap (prodPresentation (prodPresentation d₀.pres d₁.pres) Lpres) d₀.pres
      (pwFst V₀ V₁) := comp_isComputable hπAB (proj₀_isComputable d₀.pres d₁.pres)
  have hp1 : IsComputableMap (prodPresentation (prodPresentation d₀.pres d₁.pres) Lpres) d₁.pres
      (pwSnd V₀ V₁) := comp_isComputable hπAB (proj₁_isComputable d₀.pres d₁.pres)
  have heval0 : IsComputableMap (prodPresentation (prodPresentation d₀.pres d₁.pres) Lpres) P₀
      ((evalMap L V₀).comp (paired (pwFst V₀ V₁) (pwArg V₀ V₁))) :=
    comp_isComputable (paired_isComputable hp0 hπL)
      (evalMap_isComputable Lpres P₀ d₀.gN d₀.incl0 d₀.incl1 d₀.eq1
        d₀.hgN d₀.hgNp d₀.hincl0 d₀.hincl0p d₀.hincl1 d₀.hincl1p d₀.heq1 d₀.heq1p)
  have heval1 : IsComputableMap (prodPresentation (prodPresentation d₀.pres d₁.pres) Lpres) P₁
      ((evalMap L V₁).comp (paired (pwSnd V₀ V₁) (pwArg V₀ V₁))) :=
    comp_isComputable (paired_isComputable hp1 hπL)
      (evalMap_isComputable Lpres P₁ d₁.gN d₁.incl0 d₁.incl1 d₁.eq1
        d₁.hgN d₁.hgNp d₁.hincl0 d₁.hincl0p d₁.hincl1 d₁.hincl1p d₁.heq1 d₁.heq1p)
  exact curry_isComputable (prodPresentation d₀.pres d₁.pres) Lpres P₂ d₂.gN d₂.incl0 d₂.incl1
    d₂.eq1 d₂.hgN d₂.hgNp d₂.hincl0 d₂.hincl0p d₂.hincl1 d₂.hincl1p d₂.heq1 d₂.heq1p
    (comp_isComputable (paired_isComputable heval0 heval1) hh)
end Scott1980.Neighborhood.Exercise724
