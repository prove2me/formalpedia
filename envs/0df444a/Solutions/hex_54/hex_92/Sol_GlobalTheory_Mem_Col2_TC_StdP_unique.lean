-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.StdP.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:53:05.421357+00:00
-- url     : https://prove2.me/submissions/d218816e-ce59-4430-b8fe-300c2d525600

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_24.hex_4c.Def_Formalism_LocalToGlobal_KernelLattices_KerMemPin
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Theorems.hex_6a.hex_47.Thm_GlobalTheory_Mem_Col2_TC_StdP_lat_eq
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
variable (l0 : I.Law0 l) {inQ : (I.rec7 l Z).what₂.Tup → HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F) → Prop}
  {T : Formalism.L2.Herm.TwChTied (I.rec7 l Z) inQ} {H : Formalism.L2.Herm.HermColsCh (I.rec7 l Z)} {J : Formalism.L2.Herm.TwChJointS T H}
  {F : ∀ u, FormsTiedSym (I.rec7 l Z) u (H.Ch u) (H.chOf u)}
variable {I l Z l0} {W : TwFormsTiedS (I.rec7 l Z) (I.tw l l0 Z) T J F} {Lv : SymmetricTwistedLevelData W}
namespace GlobalTheory.Mem.Col2.TC
namespace StdP
theorem _root_.solution {P P' : TwPTiedS Lv} {E : TwPEvzS P} {E' : TwPEvzS P'} (h : I.StdP l Z l0 P E) (h' : I.StdP l Z l0 P' E') (u a) :
    E.eWz u a = E'.eWz u a ∧ ∀ ha, (∀ c, (P.cls u a ha).lat c = (P'.cls u a ha).lat c) ∧
      ∀ h1, (P.til u a ha h1).z0 = (P'.til u a ha h1).z0 :=
  ⟨LinearEquiv.ext fun z => (h.eWz u a z).trans (h'.eWz u a z).symm,
    fun ha => ⟨fun c => (h.lat_eq u a ha c).trans (h'.lat_eq u a ha c).symm,
      fun h1 => (h.z0 u a ha h1).trans (h'.z0 u a ha h1).symm⟩⟩
end StdP
end GlobalTheory.Mem.Col2.TC
