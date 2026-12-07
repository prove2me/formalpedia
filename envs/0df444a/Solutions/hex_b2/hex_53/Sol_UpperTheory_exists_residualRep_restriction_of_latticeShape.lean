-- Prove2me | solution 1 for UpperTheory.exists_residualRep_restriction_of_latticeShape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:47:22.200486+00:00
-- url     : https://prove2.me/submissions/31f08c8d-8114-436b-a47e-f6c585690732

import Definitions.hex_2b.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_LowAdj
import Definitions.hex_57.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FlagsAndDiagonals_UpConj
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_56.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_DiagGsp
import Definitions.hex_3d.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_ConjFlag
import Definitions.hex_3c.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_ShapeQ
import Definitions.hex_3c.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_MuPow
import Definitions.hex_08.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_PlaceMove
import Definitions.hex_fe.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RootsOfUnityShapes_KillQ
import Definitions.hex_dc.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsResidualRepRestrictionOfLatticeShape
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_ac.hex_bf.Thm_KStar_Schema_IsCost_map
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_41.hex_c6.Thm_UpperTheory_V_Ws_Cg_trans
import Theorems.hex_36.hex_d2.Thm_UpperTheory_V_Ws_Rq_conjFlag
import Theorems.hex_5e.hex_73.Thm_UpperTheory_V_Ws_Rq_killQ
import Theorems.hex_51.hex_85.Thm_UpperTheory_V_Ws_Rq_luG
import Theorems.hex_56.hex_72.Thm_UpperTheory_V_Ws_Rq_muPs
import Theorems.hex_f0.hex_39.Thm_UpperTheory_V_Ws_Rq_placeMove
import Theorems.hex_05.hex_ce.Thm_UpperTheory_V_Ws_Rq_shapeQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem cont_resQ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (F : IntermediateField ℚ Ω) [NumberField F] :
    Continuous (resQ F) := by
  haveI : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed ℚ, inferInstance⟩
  exact (galEmbTop ℚ F Ω).1.continuous
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ T : Tower D, T.Fit → ∀ (k : Type) [Field k] (a : c.O →+* k), (∀ x ∈ maximalIdeal c.O, a x = 0) → (T.fr ∅).Ok a → ∀ s : PD Unit (G ℚ Ω) k, LatShape D T.pr (resQ T.F T.g0) a s →
          ∃ s' : PD T.ι (G T.F Ω) k, (T.fr ∅).IsRes a s' ∧ T.OverQ s s' := by
  intro Ω _ _ _ l hl c D hD T hF k _ a _ _ P hS
  have hOk : T.Ok := hF.1
  have hP := hS.res.pair
  choose g hg hgD hgI using fun v : T.ι => Rq.placeMove T.F l hl.out (T.pl v) (D.pl l) (T.ovl v) (hD.pl_over l hl.out)
  have hν : ∀ x, IsUnit (a (D.th x)) := fun x => (D.th x).isUnit.map _
  have hd : ∀ x i, IsUnit (P.r x i i) := fun x i => by
    rw [hS.res.res.diag]
    exact (Units.isUnit _).map _
  have sh := fun v : T.ι => Rq.shapeQ _ _ _ (hS.supp (g v)) (hd (g v)) (hP.low ()) hS.flag
  choose n hn hb using fun v : T.ι => Rq.luG k _ (P.r (g v)) (P.n ()) (hν (g v)) (hP.mult (g v)) (hP.low ())
    (sh v).1.1 (sh v).1.2
  let Q : PD T.ι (G T.F Ω) k := ⟨P.r.comp (resQ T.F), n⟩
  have key : ∀ v, ∀ s ∈ Dec (F := T.F) (T.pl v), IsUp (adj (Q.n v) * Q.r s * Q.n v) ∧
      ∀ i, Q.ψ v i s = P.ψ () i ((g v)⁻¹ * resQ T.F s * g v) := fun v s hs =>
    Rq.conjFlag _ _ (P.r (g v)) (P.r ((g v)⁻¹ * resQ T.F s * g v)) (P.r (resQ T.F s)) _ _
      (hν (g v)) (hP.mult (g v)) (hP.low ()) (hn v) (hb v)
      (by rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]) (hP.flag () _ (hgD v s hs))
  have hconj : ∀ (χ : G ℚ Ω →* c.Oˣ) (x y : G ℚ Ω), χ (x⁻¹ * y * x) = χ y := fun χ x y => by
    rw [map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  have hch : ∀ v, ∀ s ∈ Dec (F := T.F) (T.pl v), ∀ i, Q.ψ v i s = a (chi D T.pr i (resQ T.F s)) := fun v s hs i => by
    rw [(key v s hs).2, ← hconj (chi D T.pr i) (g v)]
    exact hS.res.res.char () _ (hgD v s hs) i
  refine ⟨Q, ⟨⟨fun x => hP.mult (resQ T.F x), Rq.killQ D hD T hOk _ _ _ P.r hP.kill, hP.nrm, hn,
    fun v s hs => (key v s hs).1, fun v s hs i => ?_⟩,
    ⟨fun x i => hS.res.res.diag (resQ T.F x) i, hch, Or.inl ⟨fun x => hS.supp _, fun v => (sh v).2 _ (hn v) (hb v)⟩⟩,
    fun i j N => (hS.res.cont i j N).comp_continuous (cont_resQ T.F)⟩, rfl, fun v => ⟨(), g v, hg v, hb v⟩⟩
  refine (hch v s hs.1 i).trans ?_
  rw [chi, Rq.muPs D hD T hOk _ s hs, Units.val_one, map_one]
end UpperTheory
