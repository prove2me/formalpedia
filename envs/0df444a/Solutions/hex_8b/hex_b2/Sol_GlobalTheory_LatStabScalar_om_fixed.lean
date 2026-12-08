-- Prove2me | solution 1 for GlobalTheory.LatStabScalar.om_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:01:14.794036+00:00
-- url     : https://prove2.me/submissions/7239c57a-f56a-40c2-83a2-de7dc9c953e9

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Theorems.hex_14.hex_32.Thm_GlobalTheory_LatStabScalar_inStabAt_locPart
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c7.hex_6d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnramifiedCharacter_inStabAt_one
import Theorems.hex_07.hex_4d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnramifiedCharacter_isLatVac_at_of_all
import Theorems.hex_42.hex_cf.Thm_GlobalTheory_IntDense_mem_of_isClosed
import Theorems.hex_6f.hex_a7.Thm_GlobalTheory_LevelClosure_mem_of_isClosed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_b5.hex_e6.Thm_GlobalTheory_VacStabFixed_vacFixedAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section
open GlobalTheory GlobalTheory.LatStabScalar
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
variable {D : D7}
namespace GlobalTheory.LatStabScalar
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hΛS : IsSelfDualC S ΛS) (hΛT : IsSelfDualC T ΛT) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hvac : IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
      fun _ => True) f)
    {g : GA D S} (hg : g ∈ GfC S)
    (hgk : ∀ y, y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt S g).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E)))
    {h : GA D T} (hh : h ∈ GfC T)
    (hhk : ∀ y, y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt T h).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E)))
    (H : ∀ v, (CharUnramAt D χS v ∧ CharUnramAt D χT v) ∨
      (GlobalTheory.VacStab.locPart S v g = 1 ∧ GlobalTheory.VacStab.locPart T v h = 1)) :
    om (g, h) f = f := by
  have hm : ∀ (p q : GA D S × GA D T), om (p * q) f = om p (om q f) := fun p q => by
    rw [map_mul, Module.End.mul_apply]
  have ho : om 1 f = f := by rw [map_one, Module.End.one_apply]
  have hcont : ∀ w, Continuous fun p : GA D S × GA D T => om p f w := hW.om_cont f hf
  let K : Subgroup (GA D S × GA D T) :=
    { carrier := {p | om p f = f}
      one_mem' := ho
      mul_mem' := fun {a b} (ha : om a f = f) (hb : om b f = f) => by
        change om (a * b) f = f
        rw [hm, hb, ha]
      inv_mem' := fun {a} (ha : om a f = f) => by
        change om a⁻¹ f = f
        conv_lhs => rw [← ha]
        rw [← hm, inv_mul_cancel, ho] }
  have hK : ∀ p, p ∈ K ↔ om p f = f := fun p => Iff.rfl
  have hKc : IsClosed {p : GA D S × GA D T | om p f = f} :=
    isClosed_eq (continuous_pi hcont) continuous_const
  let KS : Subgroup (GA D S) := K.comap (MonoidHom.inl _ _)
  let KT : Subgroup (GA D T) := K.comap (MonoidHom.inr _ _)
  have hKS : IsClosed (KS : Set (GA D S)) := hKc.preimage (Continuous.prodMk_left 1)
  have hKT : IsClosed (KT : Set (GA D T)) := hKc.preimage (Continuous.prodMk_right 1)
  have h1 : g ∈ KS := GlobalTheory.LevelClosure.mem_of_isClosed D.sp.cm.sig S.gram hKS hg fun v => by
    change om (GlobalTheory.VacStab.locPart S v g, 1) f = f
    rcases H v with ⟨u1, u2⟩ | ⟨e1, -⟩
    · exact GlobalTheory.VacStabFixed.vacFixedAt D v ψ S T χS χT om hW u1 u2 ΛS ΛT hΛS hΛT f hf (isLatVac_at_of_all hvac v) _ 1
        (inStabAt_locPart hgk v) (inStabAt_one T ΛT v)
    · rw [e1, Prod.mk_one_one, ho]
  have h2 : h ∈ KT := GlobalTheory.LevelClosure.mem_of_isClosed D.sp.cm.sig T.gram hKT hh fun v => by
    change om (1, GlobalTheory.VacStab.locPart T v h) f = f
    rcases H v with ⟨u1, u2⟩ | ⟨-, e2⟩
    · exact GlobalTheory.VacStabFixed.vacFixedAt D v ψ S T χS χT om hW u1 u2 ΛS ΛT hΛS hΛT f hf (isLatVac_at_of_all hvac v) 1 _
        (inStabAt_one S ΛS v) (inStabAt_locPart hhk v)
    · rw [e2, Prod.mk_one_one, ho]
  have e : (g, h) = (g, 1) * (1, h) := by rw [Prod.mk_mul_mk, mul_one, one_mul]
  rw [e, hm]
  have h2' : om (1, h) f = f := h2
  have h1' : om (g, 1) f = f := h1
  rw [h2', h1']
end GlobalTheory.LatStabScalar
