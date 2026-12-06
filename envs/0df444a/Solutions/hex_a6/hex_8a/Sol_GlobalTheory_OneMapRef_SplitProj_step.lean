-- Prove2me | solution 1 for GlobalTheory.OneMapRef.SplitProj.step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:33:05.410307+00:00
-- url     : https://prove2.me/submissions/6453d90f-ede9-4612-a4a9-3071c9ad3b0e

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctionsStatement
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatch
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Definitions.hex_bc.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelTestFunctionMapLinearInjectiveEquivar
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_f9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeVacuaTensorCorrespondLine
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjection
import Theorems.hex_79.hex_19.Thm_GlobalTheory_AdTh_SplitClass_epsW_neg
import Theorems.hex_36.hex_7a.Thm_GlobalTheory_AdTh_SplitClass_exists_reps
import Theorems.hex_4e.hex_94.Thm_GlobalTheory_AdTh_SplitClass_norm_epsW
import Theorems.hex_1e.hex_90.Thm_GlobalTheory_AdTh_SplitClass_om_eq_smul_sum
import Theorems.hex_4a.hex_6a.Thm_GlobalTheory_AdTh_SplitClass_projA_smul
import Theorems.hex_1d.hex_09.Thm_GlobalTheory_AdTh_VacProj_proj_eq
import Theorems.hex_a3.hex_8e.Thm_GlobalTheory_Ker_Ctx_th_laws
import Theorems.hex_dc.hex_cd.Thm_GlobalTheory_Ker_HatLat_hatA_tens
import Theorems.hex_60.hex_f2.Thm_GlobalTheory_Ker_LatTens_latO_eq_hatA
import Theorems.hex_8a.hex_2a.Thm_GlobalTheory_Ker_SignVac_isLatVac_iff
import Theorems.hex_4f.hex_8b.Thm_GlobalTheory_Ker_isMov_laws
import Theorems.hex_b5.hex_cd.Thm_GlobalTheory_Ker_latVac_th_line
import Theorems.hex_e6.hex_69.Thm_GlobalTheory_Ker_onBasis_frame_period
import Theorems.hex_02.hex_29.Thm_GlobalTheory_OneMapRef_SplitProj_cartan_one
import Theorems.hex_42.hex_fc.Thm_GlobalTheory_OneMapRef_SplitProj_exists_selfDualC
import Theorems.hex_46.hex_b7.Thm_GlobalTheory_OneMapRef_SplitProj_finW_sub
import Theorems.hex_e9.hex_37.Thm_GlobalTheory_OneMapRef_SplitProj_fmt_one
import Theorems.hex_c7.hex_ff.Thm_GlobalTheory_OneMapRef_SplitProj_good
import Theorems.hex_d1.hex_d6.Thm_GlobalTheory_OneMapRef_SplitProj_span_of_vset
import Theorems.hex_51.hex_54.Thm_GlobalTheory_OneMapRef_SplitProj_th_sum
import Theorems.hex_27.hex_94.Thm_GlobalTheory_SW_TensLat_span_of_selfD
import Theorems.hex_73.hex_4e.Thm_GlobalTheory_SW_TensVac_Good_overlap
import Theorems.hex_f2.hex_c4.Thm_GlobalTheory_SW_TensVac_Good_proj
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_SW_TensVac_heisG_smul
import Theorems.hex_b9.hex_66.Thm_GlobalTheory_SW_TensVac_rho_sb
import Theorems.hex_72.hex_fa.Thm_GlobalTheory_SW_TensVac_sb_smul
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_SW_heisS_laws
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_b9.hex_a9.Thm_GlobalTheory_TensLatMove_hatA_move
import Theorems.hex_8e.hex_8c.Thm_GlobalTheory_VacuumO_vacExists
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.SplitProj
open GlobalTheory.Ker GlobalTheory.AdTh.SplitClass
variable {D : D7} {S T : HSp D}
theorem solution (C : Ctx S T) {χS χT : (AE D)ˣ →* Circle} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (hW : IsWeilDatumO C.ψ S T χS χT om) (hS : S.SigOK) (hT : T.SigOK) {w : D.host.E} (hw : IsIntegral ℤ w)
    (hw1 : w + cc w = 1) (hw2 : IdemTwo w) {B : C.Bas} (hB : C.IsB B) {LT L : Lt D.host.E T.rank}
    (hLT : IsSelfDualC T LT) (hL : SelfD C.X L) (hA : IsAA L LT) {Λ Λ₁ : Lt D.host.E S.rank}
    (hΛ : Λ ∈ Vset D.host.E S.rank 1) (hΛ₁ : Λ₁ ∈ Vset D.host.E S.rank 1) {e : AE D} (he : IsSplitIdem D e)
    {h : GA D S} (hh : SuppAt e S h) {y : (AE D)ˣ} (hy : IsDetAt e S h y) (hm : IsMov (fmtC S h) Λ Λ₁)
    {v : TF S.rank C.g} (hv : IsVac C.X C.bas w (tens Λ L) v) (κ : ℂ) :
    om (h, 1) (C.Th (C.xB B) (κ • v)) = C.Th (C.xB B)
      ((((χT y : Circle) : ℂ)⁻¹ * (Real.sqrt ((tens Λ L).relIndex (tens Λ₁ L) : ℝ) : ℂ)) •
        projA C.X C.bas w (tens Λ₁ L) (κ • v)) := by
  have g0 := good C hw hw1 hL hΛ
  have g1 := good C hw hw1 hL hΛ₁
  obtain ⟨ΛS, d0, s0⟩ := exists_selfDualC C.m.gS hΛ
  obtain ⟨ΛS₁, d1, s1⟩ := exists_selfDualC C.m.gS hΛ₁
  have l0 := LatTens.latO_eq_hatA D S T C ΛS Λ LT L s0 hA
  have l1 := LatTens.latO_eq_hatA D S T C ΛS₁ Λ₁ LT L s1 hA
  obtain ⟨-, hx, hc, -⟩ := (onBasis_frame_period D S T C).2 B hB
  have hLs := TensLat.span_of_selfD C.X hL
  obtain ⟨-, r0, -⟩ := HatLat.hatA_tens D S T C Λ L ⟨hΛ.1, span_of_vset hΛ⟩ ⟨hL.1, hLs⟩
  obtain ⟨-, r1, a1, -⟩ := HatLat.hatA_tens D S T C Λ₁ L ⟨hΛ₁.1, span_of_vset hΛ₁⟩ ⟨hL.1, hLs⟩
  obtain ⟨f, hf⟩ := GlobalTheory.VacuumO.vacExists D C.ψ C.θ C.std C.inf S T (fun _ => 1) (C.sB B) hS hT
    (cartan_one C.m.gS) (fun τ => (hc τ).1) ΛS LT d0 hLT
  obtain ⟨t, ht⟩ := (latVac_th_line D S T C w hw hw1 hw2 1 Λ hΛ L hL).2 B hB v hv f hf.2.theta hf.2.fock
    (l0 ▸ hf.2.lat)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ht
    subst ht
    obtain ⟨⟨p, hp⟩, hn⟩ := hf.2.norm
    have := hn p hp
    simp [nrm2] at this
  obtain ⟨v₁, hv₁, -⟩ := g1.vac C.sympl
  have hidx : (tens Λ L).relIndex (tens Λ₁ L) ≠ 0 := by
    intro h0
    have := g1.overlap C.idx C.sympl C.even g0 hv₁ hv
    rw [h0, Nat.cast_zero, zero_mul] at this
    exact zero_ne_one this
  have : ((tens Λ L).addSubgroupOf (tens Λ₁ L)).FiniteIndex := ⟨hidx⟩
  haveI := Fintype.ofFinite (tens Λ₁ L ⧸ (tens Λ L).addSubgroupOf (tens Λ₁ L))
  obtain ⟨R, hR, hRu⟩ := exists_reps (tens Λ L) (fun z => z ∈ tens Λ₁ L) Finset.univ
    (fun q : tens Λ₁ L ⧸ (tens Λ L).addSubgroupOf (tens Λ₁ L) => (q.out : Matrix (Fin S.rank) (Fin T.rank) D.host.E))
    fun z hz => ⟨QuotientAddGroup.mk ⟨z, hz⟩, Finset.mem_univ _,
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq'
        (QuotientAddGroup.mk ⟨z, hz⟩ : tens Λ₁ L ⧸ (tens Λ L).addSubgroupOf (tens Λ₁ L))).symm)⟩
  obtain ⟨c1, c2, c3⟩ := GlobalTheory.AdTh.VacProj.proj_eq C.idx C.sympl C.even g1 g0 hv R hR hRu
  have hc0 : (0 : ℝ) < R.card := by rw [c1]; exact Nat.cast_pos.2 (Nat.pos_of_ne_zero hidx)
  have hc0' : (R.card : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hsq : (Real.sqrt (R.card : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc0).ne'
  have hp := (g1.proj C.idx C.sympl C.even hv.1 hv₁).1
  have lin := fun φ hφ => (Ctx.th_laws D S T C _ hx φ hφ).2.1
  have hG : ∑ z ∈ R, epsW C.X w z • heisO C.ψ S T (finW S T (-z)) f = C.Th (C.xB B)
      ((t * (Real.sqrt (R.card : ℝ) : ℂ)) • (Real.sqrt (R.card : ℝ) : ℂ) • projA C.X C.bas w (tens Λ₁ L) v) := by
    have hsb : ∀ z, GlobalTheory.SW.IsSB (epsW C.X w z • heisG C.X C.bas z v) := fun z =>
      TensVac.rho_sb C.idx C.sympl C.even z hv.1
    obtain ⟨u1, u2⟩ := th_sum C hx R hsb hv.1
    rw [c2, smul_smul, smul_smul, mul_assoc t, ← Complex.ofReal_mul, Real.mul_self_sqrt hc0.le,
      Complex.ofReal_natCast, mul_inv_cancel_right₀ hc0', lin _ u1, u2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 := (Ctx.th_laws D S T C _ hx v hv.1).2.2.1 (-z)
    rw [neg_neg] at h1
    rw [lin (heisG C.X C.bas z v) (GlobalTheory.SW.heisS_laws _ _ _ _ v hv.1).1, ← h1, ht, GlobalTheory.SplitScalar.heisO_smul, smul_comm]
  have hN : hatA S T (tens Λ₁ L) ≤ (hatA S T (tens Λ L)).comap
      (nsmulAddMonoidHom ((tens Λ L).relIndex (tens Λ₁ L))) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨α, hα, z, hz, rfl⟩
    exact AddSubgroup.subset_closure ⟨α, hα, _, AddSubgroup.nsmul_relIndex_mem _ hz,
      (map_nsmul (LatTens.gen S T α) _ z).symm⟩
  have hone : IsMov (fmt T 1) L L := by
    rw [fmt_one]; exact (isMov_laws D _ L ⟨hL.1, hLs⟩).2.1
  have hom := om_eq_smul_sum hW C.inf hS hT (cartan_one C.m.gS) (fun τ => (hc τ).1) d0 d1 hLT he hh hy l0.symm l1.symm
    (GlobalTheory.TensLatMove.hatA_move D S T C h 1 Λ Λ₁ L L hm hone).1 hf R
    (fun z => finW S T (-z)) (epsW C.X w) (fun z hz => (r1 _).2 (neg_mem (hR z hz))) (fun z _ => norm_epsW C.X _ z)
    (fun u hu => by
      obtain ⟨z, hz, u', hu', rfl⟩ := (a1 u hu).2 _ (Nat.pos_of_ne_zero hidx)
      obtain ⟨z', ⟨hz', h3⟩, -⟩ := hRu _ (neg_mem hz)
      refine ⟨z', hz', ?_⟩
      rw [add_sub_right_comm, ← finW_sub]
      refine add_mem ((r0 _).2 ?_) (hN hu')
      convert neg_mem h3 using 1
      abel)
    (fun z hz z' hz' hm => by
      rw [← finW_sub, r0, neg_sub_neg, ← neg_sub, neg_mem_iff] at hm
      exact (hRu z (hR z hz)).unique ⟨hz, by rw [sub_self]; exact zero_mem _⟩ ⟨hz', hm⟩)
    (fun F hF hFl z hz => by
      have := (SignVac.isLatVac_iff D S T C w hw hw1 hw2 1 Λ₁ hΛ₁ L hL F hF).1 hFl _ (neg_mem (hR z hz))
      rwa [epsW_neg] at this)
    (by
      rw [hG]
      refine ((latVac_th_line D S T C w hw hw1 hw2 1 Λ₁ hΛ₁ L hL).1 _ hx _ (TensVac.sb_smul _ c3.1)).2 fun z hz => ?_
      rw [TensVac.heisG_smul, smul_comm, c3.2.2 z hz])
  rw [hG, ht, map_smul, lin _ c3.1, lin _ hp, smul_smul, smul_smul] at hom
  rw [projA_smul C.idx C.sympl C.even g1 _ hv.1, smul_smul, lin _ hp, lin _ hv.1, map_smul,
    ← inv_smul_smul₀ ht0 (om (h, 1) _), hom, smul_smul, smul_smul, ← c1]
  congr 1
  field_simp
