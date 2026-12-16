-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:07:05.725999+00:00
-- url     : https://prove2.me/submissions/bcedb68f-2f0d-44fd-9142-471badeeb81f

import Mathlib
import Definitions.hex_71.hex_bf.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoRead
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompEmbEqOfFrBor
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FrBorDiagUnique
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_da.hex_18.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoReadOfGeo
import Theorems.hex_cd.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Plug_GeoReadModel_comp_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3a.hex_aa.Thm_GlobalTheory_FrameRelCheck_frBor_diag_unique
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_98.hex_98.Thm_GlobalTheory_LocTriv_comp_eq
import Theorems.hex_72.hex_5d.Thm_GlobalTheory_Reg_GenericFlagInj_comp_eq
import Theorems.hex_27.hex_09.Thm_GlobalTheory_SS_Extends_comp_eq
import Theorems.hex_d8.hex_71.Thm_GlobalTheory_ZV_ActsBy_comp_eq
import Theorems.hex_fe.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_TB_JGPf_comp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel
open CategoryTheory NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar.Rec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {S : Finset ℕ}
  {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y S RM Fx} {Fr : Small.GenFrame Or} {h : GenFrEx Xo c} {Z : Comp Xo c}
namespace GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel
theorem _root_.solution {R R' : Reading Fr h Z} (g : GeoRead R) (g' : GeoRead R') : R = R' := by
  letI := Small.cstAlg Or
  have hφ : R.φ = R'.φ := eq_of_heq (comp_eq g g').2
  obtain ⟨φ, hc, t, hr, hd⟩ := R
  obtain ⟨φ', hc', t', hr', hd'⟩ := R'
  obtain rfl : φ = φ' := hφ
  obtain ⟨y, hm, hb⟩ := g
  obtain ⟨y', hm', hb'⟩ := g'
  obtain rfl : y = y' := (GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c _ _ _ (genFr h Z)).1 _ _ hm hm'
  obtain rfl : t = t' := GlobalTheory.FrameRelCheck.frBor_diag_unique _ _ _ _ hb hb'
  rfl
end GlobalTheory.CompanionTheory.Ar.Plug.GeoReadModel
