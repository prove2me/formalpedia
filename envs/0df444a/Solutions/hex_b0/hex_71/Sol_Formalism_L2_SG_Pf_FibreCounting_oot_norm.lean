-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibreCounting.oot_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:24:34.472201+00:00
-- url     : https://prove2.me/submissions/2128d6ae-f5c0-411a-839e-2dd22e65e5cd

import Mathlib
import Definitions.hex_3c.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SubMemOfIndQ
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_c7.hex_01.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpFibreConstOf
import Theorems.hex_b2.hex_95.Thm_Formalism_L2_SG_Pf_FibreCounting_OO_right
import Theorems.hex_58.hex_cd.Thm_Formalism_L2_SG_Pf_FibreCounting_OO_empty
import Theorems.hex_63.hex_06.Thm_Formalism_L2_SG_Pf_FibreCounting_norm_hsEmb_right
import Theorems.hex_bf.hex_46.Thm_Formalism_L2_SG_Pf_FibreCounting_norm_hsEmb_smul
import Theorems.hex_60.hex_e8.Thm_Formalism_L2_SG_Pf_FibreCounting_roset_congr
import Theorems.hex_03.hex_e4.Thm_Formalism_L2_SG_Pf_FibreCounting_isSFund_congr
import Theorems.hex_b5.hex_41.Thm_Formalism_L2_SG_Pf_FibreCounting_roset_c
import Theorems.hex_f2.hex_f4.Thm_Formalism_L2_SG_Pf_FibreCounting_sinf_of_fix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_db.hex_5b.Thm_Formalism_L2_SG_Pf_FibreCounting_fib_c
import Theorems.hex_41.hex_27.Thm_Formalism_L2_SG_Pf_FibreCounting_fib_dec
import Theorems.hex_a0.hex_32.Thm_Formalism_L2_SG_Pf_FibreCounting_nlam_isom
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_67.hex_a1.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_apply
import Theorems.hex_48.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_sinfU_inv
import Theorems.hex_8b.hex_8a.Thm_Formalism_L2_SG_TermOp_Vanish_isSF_image_mul
import Theorems.hex_33.hex_bf.Thm_Formalism_L2_SG_TermOp_Vanish_oo_rel
import Theorems.hex_1a.hex_3b.Thm_Formalism_L2_SG_TermOp_Vanish_psiInfU_norm
import Theorems.hex_dd.hex_c5.Thm_Formalism_L2_SG_TermOp_Vanish_ratLink_unique
import Theorems.hex_95.hex_31.Thm_Formalism_L2_SG_TermOp_Vanish_roset_conj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_63.hex_c1.Thm_P2M_Formalism_L2_SG_Pf_FibreCounting_lam__eq_5f005e5427e5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Matrix
namespace Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup V']
  [InnerProductSpace ℂ V']
variable {G : Type*} [Group G] [MeasurableSpace G]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ V']
end Gen
section Amp
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
set_option maxHeartbeats 1000000 in
private theorem exists_isSFund_ROinf_of_toTerm_eq (hR : RatPt) {s s' : TT Y u u'} (h : s.toTerm = s'.toTerm)
    (hs : ∃ Ω, IsSFund X.B.I (ROinf s) Ω) : ∃ Ω, IsSFund X.B.I (ROinf s') Ω := by
  obtain ⟨c, hcI, hcg, hcfix, n, hn, ν, hν, hlin⟩ := fib_c h
  obtain ⟨hl, -⟩ := fib_dec h
  have hl' := lam'_eq h
  obtain ⟨xn, hxn⟩ := hR D X n (nlam_isom hn)
  obtain ⟨Ω, hΩ⟩ := hs
  have e1 : ROinf s' = ROset X (X.Fu u) (X.Fu u') s.lam s.lam' (n * s.lin * ν) := by
    have hr := roset_c (X := X) (F0 := X.Fu u) (Λ := s.lam) (n * s.lin * ν) ⟨hcI, hcg⟩ hcfix
    rw [← hlin] at hr
    exact (roset_congr (F0 := X.Fu u) (F0' := X.Fu u') (γ₁ := s'.lin) hl.symm hl'.symm rfl).trans hr
  have hS : ∀ σ, σ ∈ ROinf s' ↔ xn.1⁻¹ * σ * xn.1 ∈ ROinf s := by
    intro σ
    rw [e1]
    have hc := Formalism.L2.SG.TermOp.Vanish.roset_conj (X := X) (γ := s.lin) hn hν hxn (xn.1⁻¹ * σ * xn.1)
    have hsimp : xn.1 * (xn.1⁻¹ * σ * xn.1) * xn.1⁻¹ = σ := by group
    rw [hsimp] at hc
    exact hc.symm
  exact ⟨_, Formalism.L2.SG.TermOp.Vanish.isSF_image_mul xn.1 hS hΩ⟩
private theorem norm_hsEmb_OOt_eq_of_toTerm_eq (hR : RatPt) (hC : ChiTrivialC) {s s' : TT Y u u'} (h : s.toTerm = s'.toTerm)
    (hs : ∃ Ω, IsSFund X.B.I (ROinf s) Ω) (hs' : ∃ Ω, IsSFund X.B.I (ROinf s') Ω) :
    ‖Formalism.L2.SG.PackageTie.hsEmb (OOt s')‖ = ‖Formalism.L2.SG.PackageTie.hsEmb (OOt s)‖ := by
  obtain ⟨c, hcI, hcg, hcfix, n, hn, ν, hν, hlin⟩ := fib_c h
  obtain ⟨hl, -⟩ := fib_dec h
  have hl' := lam'_eq h
  obtain ⟨xn, hxn⟩ := hR D X n (nlam_isom hn)
  obtain ⟨xν, hxν⟩ := hR D X ν (nlam_isom hν)
  obtain ⟨xc, hxc⟩ := hR D X c hcI
  have hl2 : RatLink X (xn * s.rep.1.1 * xν * xc) s'.lin := by
    rw [hlin]
    exact Formalism.L2.SG.TermOp.Vanish.ratLink_mul (X := X)
      (Formalism.L2.SG.TermOp.Vanish.ratLink_mul (X := X)
        (Formalism.L2.SG.TermOp.Vanish.ratLink_mul (X := X) hxn s.rep.2.1) hxν) hxc
  have hpt : s'.pt = xn * s.rep.1.1 * xν * xc :=
    Formalism.L2.SG.TermOp.Vanish.ratLink_unique (X := X) s'.rep.2.1 hl2
  have hsinv : xc.1⁻¹ ∈ X.SinfU u' := Formalism.L2.SG.RealObj.InfCut.sinfU_inv X u' (sinf_of_fix hxc hcfix)
  have hΩp : IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') s.lam s.lam' s.rep.1.2) (FundOf s) := by
    unfold Formalism.L2.SG.TermOp.FundOf
    rw [dif_pos hs]
    exact hs.choose_spec
  have e1 : ROinf s' = ROset X (X.Fu u) (X.Fu u') s.lam s.lam' (n * s.lin * ν) := by
    have hr := roset_c (X := X) (F0 := X.Fu u) (Λ := s.lam) (n * s.lin * ν) ⟨hcI, hcg⟩ hcfix
    rw [← hlin] at hr
    exact (roset_congr (F0 := X.Fu u) (F0' := X.Fu u') (γ₁ := s'.lin) hl.symm hl'.symm rfl).trans hr
  have hΩq : IsSFund X.B.I (ROset X (X.Fu u) (X.Fu u') s.lam s.lam' (n * s.rep.1.2 * ν)) (FundOf s') := by
    have h2 : IsSFund X.B.I (ROinf s') (FundOf s') := by
      unfold Formalism.L2.SG.TermOp.FundOf
      rw [dif_pos hs']
      exact hs'.choose_spec
    exact isSFund_congr e1 h2
  have key := Formalism.L2.SG.TermOp.Vanish.oo_rel Formalism.L2.SG.Pf.nLamNinf_holds hC Y s.mem s.mem' s.rep
    hn hν hxn hxν hΩp hΩq
  have hOO : OOt s' = conj (X.psiInfU u' xc.1⁻¹) •
      ((X.psiInfU u xn.1 * X.psiInfU u' xν.1) • OOt s).comp
        ((Formalism.L2.SG.RealObj.InfCut.piIso X u' xc.1⁻¹ hsinv).symm.toContinuousLinearEquiv :
          X.Vpi u' →L[ℂ] X.Vpi u') := by
    have := FiniteDimensional.complete ℂ (X.Vpi u)
    show OO (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf s') (X.Wu u) (X.Wu u') s'.pt.1 = _
    rw [hpt, Prod.fst_mul, OO_right _ _ _ _ _ xc.1 _ _ (fun x => by
      rw [Formalism.L2.SG.RealObj.InfCut.piIso_apply]
      exact (X.Wu_spec u').1 _ hsinv x), key]
    rfl
  have hb : ‖conj (X.psiInfU u' xc.1⁻¹)‖ = 1 :=
    (Complex.norm_conj _).trans (Formalism.L2.SG.TermOp.Vanish.psiInfU_norm X u' _)
  have hk : ‖X.psiInfU u xn.1 * X.psiInfU u' xν.1‖ = 1 := by
    rw [norm_mul, Formalism.L2.SG.TermOp.Vanish.psiInfU_norm, Formalism.L2.SG.TermOp.Vanish.psiInfU_norm, one_mul]
  rw [hOO, norm_hsEmb_right _ _ hb, norm_hsEmb_smul _ _ hk]
end Amp
end Formalism.L2.SG.Pf.FibreCounting
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibreCounting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.FibreCounting
theorem _root_.solution (hR : RatPt) (hC : ChiTrivialC) {s s' : TT Y u u'} (h : s.toTerm = s'.toTerm) :
    ‖Formalism.L2.SG.PackageTie.hsEmb (OOt s')‖ = ‖Formalism.L2.SG.PackageTie.hsEmb (OOt s)‖ := by
  by_cases hs : ∃ Ω, IsSFund X.B.I (ROinf s) Ω
  · exact norm_hsEmb_OOt_eq_of_toTerm_eq hR hC h hs (exists_isSFund_ROinf_of_toTerm_eq hR h hs)
  · by_cases hs' : ∃ Ω, IsSFund X.B.I (ROinf s') Ω
    · exact absurd (exists_isSFund_ROinf_of_toTerm_eq hR h.symm hs') hs
    · have e : ∀ t : TT Y u u', ¬ (∃ Ω, IsSFund X.B.I (ROinf t) Ω) → OOt t = 0 := fun t ht => by
        have := FiniteDimensional.complete ℂ (X.Vpi u)
        show OO (Formalism.L2.SG.ProjRows.muInf X.B.I) (FundOf t) (X.Wu u) (X.Wu u') t.pt.1 = 0
        unfold Formalism.L2.SG.TermOp.FundOf
        rw [dif_neg ht]
        exact OO_empty _ _ _ _
      rw [e s hs, e s' hs']
end Formalism.L2.SG.Pf.FibreCounting
