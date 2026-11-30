-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MQ.tf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:07:58.14301+00:00
-- url     : https://prove2.me/submissions/b915b6e6-d1f4-4ca6-b3c0-e3bc029f69d4

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Theorems.hex_7a.hex_94.Thm_Formalism_MainNotions_N_Ln34_MQ_smulLA_eq
import Theorems.hex_d0.hex_22.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_comm
import Theorems.hex_eb.hex_87.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_unit
import Theorems.hex_e2.hex_1b.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}
namespace Formalism.MainNotions.N.Ln34.MQ
theorem _root_.solution (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
    (hπu : IsUnit (algebraMap (LetA O n) W.EE π'))
    (h1 : NL W T Pt π' Eπ h' c ≤ LamLA W T π' Eπ h' c ⊤)
    (h5 : ∀ x ∈ LamLA W T π' Eπ h' c ⊤, ∀ k : ℕ, ((PD.p : ℕ) : O) ^ k • x ∈ NL W T Pt π' Eπ h' c →
      x ∈ NL W T Pt π' Eπ h' c)
    (hsat : ∀ a : O, a ≠ 0 → ∀ z : LA W T π' c, smulLA W T π' c π' z ∈ LinearMap.range (toLA W T π' c ⊤) →
      a • z ∈ LinearMap.range (toLA W T π' c ⊤) → z ∈ LinearMap.range (toLA W T π' c ⊤))
    (hℓ : ∀ a : O, a ≠ 0 → ∃ (k : ℕ) (b : O), ((PD.p : ℕ) : O) ^ k = b * a) :
    ∀ (a : O) (q : QL W T Pt π' Eπ h' c), a ≠ 0 → a • q = 0 → q = 0 := by
  intro a q ha haq
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [← map_smul] at haq
  have hax := (Submodule.Quotient.mk_eq_zero _).1 haq
  obtain ⟨y, hyN, hyx⟩ := hax
  replace hyx : smulLA W T π' c (π' ^ 1) y = a • x := hyx
  set pu : W.EEˣ := hπu.unit with hpu
  have hpuv : algebraMap (LetA O n) W.EE π' = (pu : W.EE) := hπu.unit_spec.symm
  set z : LA W T π' c := smulE W T π' c ((pu⁻¹ : W.EEˣ) : W.EE) x with hzdef
  have hzx : smulLA W T π' c π' z = x := by rw [smulLA_eq, hpuv, hzdef, smulE_unit]
  have hyz : a • z = y := by
    have e1 : y = smulE W T π' c ((pu⁻¹ : W.EEˣ) : W.EE) (smulLA W T π' c (π' ^ 1) y) := by
      rw [pow_one, smulLA_eq, hpuv, smulE_unit']
    rw [e1, hyx, map_smul]
  have hzL : z ∈ LamLA W T π' Eπ h' c ⊤ := by
    show smulLA W T π' c (Eπ ^ h') z ∈ LinearMap.range (toLA W T π' c ⊤)
    refine hsat a ha _ ?_ ?_
    · rw [smulLA_eq, smulLA_eq, smulE_comm, ← smulLA_eq, ← smulLA_eq, hzx]
      exact hx
    · rw [← map_smul, hyz]
      exact h1 hyN
  have hzN : z ∈ NL W T Pt π' Eπ h' c := by
    obtain ⟨k, b, hk⟩ := hℓ a ha
    refine h5 z hzL k ?_
    rw [hk, mul_smul, hyz]
    exact Submodule.smul_mem _ _ hyN
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨z, hzN, ?_⟩
  rw [pow_one, hzx]
  rfl
end Formalism.MainNotions.N.Ln34.MQ
