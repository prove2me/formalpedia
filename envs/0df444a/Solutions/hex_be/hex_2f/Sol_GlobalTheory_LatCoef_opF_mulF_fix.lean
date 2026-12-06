-- Prove2me | solution 1 for GlobalTheory.LatCoef.opF_mulF_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:25:29.180077+00:00
-- url     : https://prove2.me/submissions/0fc6f5c3-a91b-4696-b74b-625402ce0ea3

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_2c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceStabilizersFixWeilLatticeVacuum
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_0a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeIntertwinerCoefficientAtPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f5.hex_9e.Thm_GlobalTheory_FinWeilO_XF_coe_nsmul
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_FinWeilO_coe_mulF
import Theorems.hex_58.hex_74.Thm_GlobalTheory_FinWeilO_coe_opF
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_FinWeilO_exists_half_of_nonSplit
import Theorems.hex_b7.hex_fa.Thm_GlobalTheory_FinWeilO_isHeis_opF
import Theorems.hex_24.hex_5b.Thm_GlobalTheory_FinWeilO_phase_half
import Theorems.hex_b7.hex_89.Thm_GlobalTheory_FinWeilO_phase_two
import Theorems.hex_84.hex_26.Thm_GlobalTheory_FinWeil_IsHeis_comp_of_mem
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_6e.hex_2c.Thm_GlobalTheory_PlaceModel_idem_smul_mem
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_PlaceModel_latO_le_top
import Theorems.hex_8a.hex_6e.Thm_GlobalTheory_PlaceModel_placeIdem_smul_mem
import Theorems.hex_d1.hex_32.Thm_GlobalTheory_SplitScalar_idem_smul_mem
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_a0.hex_dd.Thm_GlobalTheory_VecInvInert_idem_smul_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatCoef
open GlobalTheory.SplitScalar GlobalTheory.FinWeil GlobalTheory.WeilParts GlobalTheory.FinWeilO
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
namespace GlobalTheory.LatCoef
theorem _root_.solution {hψ : IsCharAF D.host.F ψ} {w : 𝓞 D.host.E} {lam : ℕ →* ℂ}
    {Om : GA D S × GA D T →* Module.End ℂ (thetaSub ψ S T)} (h : IsLatRep hψ ΛS ΛT w lam Om)
    {v : HeightOneSpectrum (𝓞 D.host.F)} {ε : AF D.host.F} (hε : IsPlaceIdem D v ε) {f : thetaSub ψ S T}
    (hf : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun u => u = v) f) {a : XF S T} (ha : a ∈ latF S T ΛS ΛT) :
    opF hψ S T w (mulF S T (algebraMap (AF D.host.F) (AE D) ε) a) f = f := by
  have H := isHeis_opF hψ S T h.hw
  obtain ⟨x, hxdef⟩ : ∃ x, x = mulF S T (algebraMap (AF D.host.F) (AE D) ε) a := ⟨_, rfl⟩
  rw [← hxdef]
  have hu : (x : WO S T) ∈ latO S T ΛS ΛT fun u => u = v := by
    rw [hxdef, coe_mulF]
    exact GlobalTheory.PlaceModel.placeIdem_smul_mem hε ha
  have hxA : x ∈ latF S T ΛS ΛT := GlobalTheory.PlaceModel.latO_le_top _ hu
  have hεx := GlobalTheory.VecInvInert.idem_smul_eq hε hu
  by_cases hs : ∃ e : AE D, IsSplitIdem D e ∧ e + cA D e = algebraMap (AF D.host.F) (AE D) ε
  · obtain ⟨e, he, he2⟩ := hs
    have hhalf : ∀ e', IsSplitIdem D e' → mulF S T e' x ∈ latF S T ΛS ΛT ∧ opF hψ S T w (mulF S T e' x) f = f := by
      intro e' he'
      have h1 : e' • (x : WO S T) ∈ latO S T ΛS ΛT fun _ => True := idem_smul_mem he'.1 _ hxA
      have h2 : e' • (x : WO S T) ∈ latO S T ΛS ΛT fun u => u = v := by
        have h3 := GlobalTheory.PlaceModel.placeIdem_smul_mem hε h1
        rwa [smul_comm, hεx] at h3
      refine ⟨h1, Subtype.ext ?_⟩
      rw [coe_opF, phase_half he' w (isHalf_smul he'.1 _), one_smul, coe_mulF]
      exact hf.2 e' he' _ h2 (isHalf_smul he'.1 _)
    have he' := isSplitIdem_conj he
    have hx : x = mulF S T e x + mulF S T (cA D e) x := XF.ext (by
      rw [XF.coe_add, coe_mulF, coe_mulF, ← add_smul, he2, hεx])
    rw [hx, ← H.comp_of_mem h.sd (hhalf e he).1 (hhalf _ he').1, (hhalf _ he').2, (hhalf e he).2]
  · obtain ⟨b, hb, hb2⟩ := exists_half_of_nonSplit (⟨hε, hs⟩ : NonSplitAt D v ε)
    have h1 : 2 • (b • x) = x := XF.ext (by
      show 2 • (b • (x : WO S T)) = x
      rw [two_nsmul, ← add_smul, ← two_mul, hb2, hεx])
    have h2 : b • (x : WO S T) ∈ latO S T ΛS ΛT fun u => u = v :=
      GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ b hb _ hu
    have h3 : b • x ∈ latF S T ΛS ΛT := GlobalTheory.PlaceModel.latO_le_top _ h2
    apply Subtype.ext
    rw [coe_opF]
    nth_rewrite 1 [← h1]
    rw [phase_two h.sd w h3, one_smul, ← h1, XF.coe_nsmul]
    exact hf.1 _ h2
end GlobalTheory.LatCoef
