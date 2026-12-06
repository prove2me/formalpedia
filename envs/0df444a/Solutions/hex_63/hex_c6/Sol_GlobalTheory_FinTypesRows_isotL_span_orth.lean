-- Prove2me | solution 1 for GlobalTheory.FinTypesRows.isotL_span_orth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:36.104037+00:00
-- url     : https://prove2.me/submissions/d015c082-9c56-46e7-be2b-01a54b95d408

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_3c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteClass
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_93.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PostOnMemGoodPart
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_cd.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationPrincipalLevelEqCoreLevelOpen
import Definitions.hex_8b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCongruenceConjContainsCongruenceStatement
import Definitions.hex_17.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongruenceLevelMapsIntoLatticeCongruenceStatement
import Definitions.hex_7a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongruenceLevelContainedStatement
import Definitions.hex_fb.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCongruenceInLevelCharacterOneStatement
import Definitions.hex_af.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurPairingInvariantUnderStandardGroupStatement
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAdmissibleUnitaryMemSupIsotypicPartsStatement
import Definitions.hex_e1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelVectorSumOfIsotypicPiecesStatement
import Definitions.hex_53.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFiniteTypesIsotypicPartsSpanOrthogonal
import Theorems.hex_91.hex_72.Thm_Formalism_IndefR_Mult_mem_goodPart
import Theorems.hex_5c.hex_f9.Thm_Formalism_IndefR_Mult_postOn_apply
import Theorems.hex_79.hex_ec.Thm_GlobalTheory_FinTypesRows_isMultMap_relevel
import Theorems.hex_6e.hex_fb.Thm_GlobalTheory_FinTypesRows_isotIn_le
import Theorems.hex_55.hex_37.Thm_GlobalTheory_FinTypesRows_isotIn_stable
import Theorems.hex_21.hex_11.Thm_GlobalTheory_FinTypesRows_levN_open
import Theorems.hex_e2.hex_31.Thm_GlobalTheory_FinTypesRows_levOK_levS
import Theorems.hex_7d.hex_9d.Thm_GlobalTheory_FinTypesRows_mem_Minf_of
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_FinTypesRows_minf_adm
import Theorems.hex_be.hex_6b.Thm_GlobalTheory_FinTypesRows_minf_sesq
import Theorems.hex_ed.hex_3f.Thm_GlobalTheory_FinTypesRows_minf_smooth
import Theorems.hex_5b.hex_a2.Thm_GlobalTheory_FinTypesRows_minf_stable
import Theorems.hex_7d.hex_67.Thm_GlobalTheory_FinTypesRows_mult_of_minf
import Theorems.hex_78.hex_a3.Thm_GlobalTheory_IsotOrth_isotIn_orthogonal
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_c3.hex_10.Thm_GlobalTheory_T_kernel_vector_sum_of_isotypic_pieces
import Theorems.hex_af.hex_35.Thm_GlobalTheory_T_schur_pairing_invariant_under_standard_group
import Theorems.hex_d7.hex_b3.Thm_GlobalTheory_T_smooth_admissible_unitary_mem_sup_isotypic_parts
import Theorems.hex_47.hex_d6.Thm_GlobalTheory_T_unitary_congruence_conj_contains_congruence
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open scoped TensorProduct
namespace Formalism.IndefR.principalLevelFrame
section ConcProofs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] _root_.Formalism.IndefR.principalLevelFrame.instCMHost'
variable {D : Formalism.BasicNotions.D7} {V : Formalism.BasicNotions.TH.HSp D} {n : ℕ}
variable {Sp : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)}
variable {M : Mult.DSModel V Sp} {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
variable {e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)}
end ConcProofs
end Formalism.IndefR.principalLevelFrame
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.FinTypesRows
theorem solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (θ : InfFam D) (M : DSModel V S) (P : principalLevelFrame.RowPsi V D.R.r) (hF : D.host.F = maximalRealSubfield D.host.E) (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) (e : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ)) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), Inputs D → V.SigOK → IsInfFam θ → StdFrame hF P → μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ → (∃ (s : Finset (GA D V)) (c : GA D V → ℂ), (∀ g ∈ s, g ∈ GfC V) ∧ e = ∑ g ∈ s, c g • principalLevelFrame.rtA g) → (⨆ π, principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π) = goodPart θ M (levS V β L) (levChi V β L) e ∧ ∀ π π', ¬ π.Iso π' → ∀ x ∈ principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π, ∀ y ∈ principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) e π', ipM M μ 𝓕 x y = 0 := by
  intro D V S θ M P hF β L e μ 𝓕 hI hV hθ hStd hμ h𝓕 he
  have hc : principalLevelFrame.CongConj D.host.E D.R.r := GlobalTheory.T.unitary_congruence_conj_contains_congruence D.host.E D.R.r
  obtain ⟨hsesq, hherm, hpos⟩ := minf_sesq (θ := θ) (M := M) μ 𝓕 P hI.schur hV hθ hμ h𝓕
  have hstab : ∀ h, ∀ x ∈ principalLevelFrame.Minf θ P M, principalLevelFrame.actM P M h x ∈ principalLevelFrame.Minf θ P M :=
    fun h x hx => minf_stable P hc h hx
  have hinv := GlobalTheory.T.schur_pairing_invariant_under_standard_group D V S θ M D.R.r P μ 𝓕 hI.schur hV hθ hμ h𝓕
  have hadm := minf_adm (M := M) P hI.hc hV hθ (levN_open P hStd)
  have hsm : ∀ x ∈ principalLevelFrame.Minf θ P M, ∃ N : ℕ, 0 < N ∧ ∀ κ, Formalism.L2.NG.Cong D.host.E D.R.r N κ → principalLevelFrame.actM P M κ x = x :=
    fun x hx => minf_smooth P hx
  have horth := GlobalTheory.IsotOrth.isotIn_orthogonal D D.R.r (MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) (ipM M μ 𝓕)
    hsesq hherm hpos hstab hinv hadm
  refine ⟨le_antisymm (iSup_le fun π => inf_le_left) ?_, fun π π' hne x hx y hy => horth π π' hne x hx.2 y hy.2⟩
  intro T hT
  have hTm := (mem_goodPart θ M (levS V β L) (levChi V β L) e T).1 hT

  obtain ⟨N0, hN0, h0⟩ := levOK_levS P hStd β L
  have hTC : T ∈ principalLevelFrame.Minf θ P M := by
    refine mem_Minf_of P hN0 ?_
    have hl := principalLevelFrame.mult_lev hTm.1
    rw [GlobalTheory.MultMem.mem_mult_iff]
    rw [GlobalTheory.MultMem.mem_mult_iff] at hTm
    exact isMultMap_relevel hTm.1 fun v k hk g => by
      obtain ⟨κ, hκ, rfl⟩ := hk
      rw [hl v _ (h0 κ hκ).1 g, (h0 κ hκ).2]

  let O : Option (levS V β L) → MMap M →ₗ[ℂ] MMap M := fun i => match i with
    | none => postOn M e - LinearMap.id
    | some k => postOn M (principalLevelFrame.rtA k.1) - levChi V β L k.1 • LinearMap.id
  have hJf : ∀ k ∈ levS V β L, k ∈ GfC V := fun k hk => hk.1
  have hrt : ∀ π, ∀ k ∈ GfC V, ∀ x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π,
      postOn M (principalLevelFrame.rtA k) x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π := by
    intro π k hk x hx
    obtain ⟨h, rfl⟩ := P.onto k hk
    exact isotIn_stable _ _ π h hx
  obtain ⟨s, c, hs, rfl⟩ := he
  have hpres : ∀ i π, ∀ x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π,
      O i x ∈ principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π := by
    intro i π x hx
    rcases i with _ | k
    · show postOn M (∑ g ∈ s, c g • principalLevelFrame.rtA g) x - x ∈ _
      refine Submodule.sub_mem _ ?_ hx
      have : postOn M (∑ g ∈ s, c g • principalLevelFrame.rtA g) x = ∑ g ∈ s, c g • postOn M (principalLevelFrame.rtA g) x := by
        apply MultilinearMap.ext
        intro v
        simp [postOn_apply, LinearMap.sum_apply]
      rw [this]
      exact Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ (hrt π g (hs g hg) x hx)
    · show postOn M (principalLevelFrame.rtA k.1) x - levChi V β L k.1 • x ∈ _
      exact Submodule.sub_mem _ (hrt π k.1 (hJf k.1 k.2) x hx) (Submodule.smul_mem _ _ hx)
  have hTO : ∀ i, O i T = 0 := by
    intro i
    rcases i with _ | k
    · show postOn M (∑ g ∈ s, c g • principalLevelFrame.rtA g) T - T = 0
      rw [sub_eq_zero]
      apply MultilinearMap.ext
      intro v
      exact hTm.2 v
    · show postOn M (principalLevelFrame.rtA k.1) T - levChi V β L k.1 • T = 0
      rw [sub_eq_zero]
      apply MultilinearMap.ext
      intro v
      funext g
      exact principalLevelFrame.mult_lev hTm.1 v k.1 k.2 g
  have hspan := GlobalTheory.T.smooth_admissible_unitary_mem_sup_isotypic_parts D D.R.r (MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) (ipM M μ 𝓕) hsesq hherm hpos hstab hinv
    hadm hsm T hTC
  have hdec := GlobalTheory.T.kernel_vector_sum_of_isotypic_pieces D D.R.r (MMap M) (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) (ipM M μ 𝓕) hsesq hherm hpos horth
    (Option (levS V β L)) O hpres T hspan hTO
  have hle : (⨆ π : Formalism.L2.NG.FinTyp D.host.E D.R.r,
      (principalLevelFrame.isotIn (principalLevelFrame.actM P M) (principalLevelFrame.Minf θ P M) π ⊓ ⨅ i, LinearMap.ker (O i))) ≤
      ⨆ π, principalLevelFrame.isotL θ P M (levS V β L) (levChi V β L) (∑ g ∈ s, c g • principalLevelFrame.rtA g) π := by
    refine iSup_mono fun π => ?_
    rintro y ⟨hy, hyO⟩
    refine ⟨?_, hy⟩
    have hyO' : ∀ i, O i y = 0 := fun i => (Submodule.mem_iInf _).1 hyO i
    have hyC := isotIn_le _ _ π hy
    change y ∈ goodPart θ M (levS V β L) (levChi V β L) (∑ g ∈ s, c g • principalLevelFrame.rtA g)
    rw [mem_goodPart]
    refine ⟨mult_of_minf P hyC fun v k hk g => ?_, fun v => ?_⟩
    · have := congrFun (congrArg (fun T : MMap M => T v) (sub_eq_zero.1 (hyO' (some ⟨k, hk⟩)))) g
      exact this
    · have := congrArg (fun T : MMap M => T v) (sub_eq_zero.1 (hyO' none))
      exact this
  exact hle hdec
