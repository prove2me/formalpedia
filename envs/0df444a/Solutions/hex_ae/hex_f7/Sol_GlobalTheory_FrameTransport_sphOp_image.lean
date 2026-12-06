-- Prove2me | solution 1 for GlobalTheory.FrameTransport.sphOp_image
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:42:58.91795+00:00
-- url     : https://prove2.me/submissions/2bd1dcb4-395f-4f90-9f96-2b332b1fb24c

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardFramesMatchCompletedLatticesAtPrimeStatement
import Definitions.hex_1b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentSmulMemCompletedSelfDualLatticeStatement
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalEigenvaluesIndependentOfStandardFrame
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_FrameTransport_lamHat_idem
import Theorems.hex_e7.hex_48.Thm_GlobalTheory_FrameTransport_latMatch
import Theorems.hex_b8.hex_b5.Thm_GlobalTheory_FrameTransport_loc_iff
import Theorems.hex_04.hex_f9.Thm_GlobalTheory_FrameTransport_one_mem_KsphC
import Theorems.hex_d0.hex_7f.Thm_GlobalTheory_FrameTransport_psi_pre
import Theorems.hex_98.hex_71.Thm_GlobalTheory_FrameTransport_suppF_of_stdPsi
import Theorems.hex_e9.hex_3a.Thm_GlobalTheory_FrameTransport_suppF_one
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_02.hex_b0.Thm_GlobalTheory_SphTrans_div_conj
import Theorems.hex_62.hex_2e.Thm_GlobalTheory_SphTrans_mul_of_isPrimeIdem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
namespace GlobalTheory.FrameTransport
variable {D : D7}
theorem divAt_of_stdPsi {V V' : HSp D} {n : ℕ} {hF : D.host.F = maximalRealSubfield D.host.E}
    {Q : principalLevelFrame.RowPsi V n} {Q' : principalLevelFrame.RowPsi V' n} (hQ : StdPsi hF Q) (hQ' : StdPsi hF Q')
    (P : Pl D.host.E) (e f : Formalism.L2.Theta.AE D) (hP : IsPrimeIdem P e f) (ϖ : D.host.E) (d : List ℤ)
    (κ : Formalism.AUTREP.GAf D.host.E n) :
    DivAt V e ϖ d (Q.ψ κ) → DivAt V' e ϖ d (Q'.ψ κ) := by
  rintro ⟨hlen, hdiv⟩
  obtain ⟨hr, J, J', h1, -, hc, hL⟩ := latMatch hF Q Q' hQ hQ' P e f hP
  obtain ⟨-, -, T3, -⟩ := GlobalTheory.IdemSupport.supported_group_and_prime_idempotents V
  obtain ⟨hff, -⟩ := T3 P e f hP
  have hef : finPart D e * finPart D f = finPart D e := by
    rw [← RingHom.map_mul, GlobalTheory.SphTrans.mul_of_isPrimeIdem hP hff]
  exact ⟨hlen.trans hr.symm, GlobalTheory.SphTrans.div_conj hr (intAE D)
    (fun i => finPart D (incA D (ϖ ^ (d.getD i 0)))) hef h1 (hc κ) hL (lamHat_idem V P e f hP)
    (lamHat_idem V' P e f hP) hdiv⟩
end GlobalTheory.FrameTransport
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.FrameTransport
variable {D : D7}
variable {V V' : HSp D} {n : ℕ} {hF : D.host.F = maximalRealSubfield D.host.E}
    {Q : principalLevelFrame.RowPsi V n} {Q' : principalLevelFrame.RowPsi V' n}
open Classical
theorem solution (hQ : StdPsi hF Q) (hQ' : StdPsi hF Q') {Pr : Pl D.host.E} {d : List ℤ} {B : Finset (GA D V)}
    (hB : SphOp V Pr d B) : SphOp V' Pr d (B.image fun γ => Q'.ψ (principalLevelFrame.pre Q γ)) := by
  obtain ⟨e, f, ϖ, α, -, hpi, hϖ1, hϖ2, hd, -, -, hsα, hdiv, hsR, hcos⟩ := hB
  have hK : ∀ k ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k}, k ∈ GfC V := fun k hk => hk.1.1
  have hK' : ∀ k ∈ {k | k ∈ KsphC V' ∅ ∧ SuppF V' f k}, k ∈ GfC V' := fun k hk => hk.1.1
  have h1 : (1 : GA D V) ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k} := ⟨one_mem_KsphC V, suppF_one V f⟩

  have hαf : α ∈ GfC V := by
    obtain ⟨γ, ⟨hγ, -⟩, -⟩ := hcos.2 α ⟨1, h1, 1, h1, by simp⟩
    obtain ⟨hγf, k₁, hk₁, k₂, hk₂, hγe⟩ := hcos.1 γ hγ
    have : α = k₁⁻¹ * γ * k₂⁻¹ := by rw [hγe]; group
    rw [this]
    exact mul_mem (mul_mem (inv_mem (hK k₁ hk₁)) hγf) (inv_mem (hK k₂ hk₂))
  set a := principalLevelFrame.pre Q α with ha
  have hαa : Q.ψ a = α := psi_pre Q hαf
  refine ⟨e, f, ϖ, Q'.ψ a, fun v hv => absurd hv (Finset.notMem_empty v), hpi, hϖ1, hϖ2, hd,
    fun _ _ => Iff.rfl, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact suppF_of_stdPsi hQ hQ' f a (hαa ▸ hsα)
  · exact divAt_of_stdPsi hQ hQ' Pr e f hpi ϖ d a (hαa ▸ hdiv)
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hγ'
    have hγf := (hcos.1 γ hγ).1
    exact suppF_of_stdPsi hQ hQ' f _ ((psi_pre Q hγf).symm ▸ hsR γ hγ)
  · intro γ' hγ'
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hγ'
    obtain ⟨hγf, k₁, hk₁, k₂, hk₂, hγe⟩ := hcos.1 γ hγ
    refine ⟨Q'.into _, Q'.ψ (principalLevelFrame.pre Q k₁), (loc_iff hQ hQ' f _).1 ((psi_pre Q (hK k₁ hk₁)).symm ▸ hk₁),
      Q'.ψ (principalLevelFrame.pre Q k₂), (loc_iff hQ hQ' f _).1 ((psi_pre Q (hK k₂ hk₂)).symm ▸ hk₂), ?_⟩
    have e1 : principalLevelFrame.pre Q γ = principalLevelFrame.pre Q k₁ * a * principalLevelFrame.pre Q k₂ := by
      apply Q.inj
      rw [psi_pre Q hγf, map_mul, map_mul, psi_pre Q (hK k₁ hk₁), psi_pre Q (hK k₂ hk₂), hαa, hγe]
    rw [e1, map_mul, map_mul]
  · rintro x' ⟨k₁', hk₁', k₂', hk₂', rfl⟩
    obtain ⟨c₁, rfl⟩ := Q'.onto k₁' (hK' _ hk₁')
    obtain ⟨c₂, rfl⟩ := Q'.onto k₂' (hK' _ hk₂')
    have hc₁ := (loc_iff hQ hQ' f c₁).2 hk₁'
    have hc₂ := (loc_iff hQ hQ' f c₂).2 hk₂'
    obtain ⟨γ, ⟨hγ, hγx⟩, huniq⟩ := hcos.2 (Q.ψ c₁ * α * Q.ψ c₂) ⟨_, hc₁, _, hc₂, rfl⟩
    have hγf := (hcos.1 γ hγ).1
    have key : ∀ g : Formalism.AUTREP.GAf D.host.E n,
        (Q.ψ g)⁻¹ * (Q.ψ c₁ * α * Q.ψ c₂) ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k} ↔
        (Q'.ψ g)⁻¹ * (Q'.ψ c₁ * Q'.ψ a * Q'.ψ c₂) ∈ {k | k ∈ KsphC V' ∅ ∧ SuppF V' f k} := by
      intro g
      have := loc_iff hQ hQ' f (g⁻¹ * (c₁ * a * c₂))
      simp only [map_mul, map_inv, hαa] at this
      exact this
    refine ⟨Q'.ψ (principalLevelFrame.pre Q γ), ⟨Finset.mem_image_of_mem _ hγ, ?_⟩, ?_⟩
    · exact (key _).1 (by rw [psi_pre Q hγf]; exact hγx)
    · rintro δ' ⟨hδ', hδx⟩
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hδ'
      have hδf := (hcos.1 δ hδ).1
      have : δ = γ := huniq δ ⟨hδ, by rw [← psi_pre Q hδf]; exact (key _).2 hδx⟩
      rw [this]
