-- Prove2me | solution 1 for GlobalTheory.HolDictModel.exists_goodDict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:53:04.029501+00:00
-- url     : https://prove2.me/submissions/04e70110-1a41-4187-8d21-70a2067624dc

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_1d.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_AdelLeftInvAndContinuous
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_d0.hex_85.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDefinite_9b8e3915dac6f7ef
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HolomorphicSectionSignatureOneOne
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_AdLat_inv_mulVec_mem_hat
import Theorems.hex_7c.hex_5a.Thm_GlobalTheory_HolDictModel_exists_holModel
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_HolDictModel_fix_iff
import Theorems.hex_ff.hex_e4.Thm_GlobalTheory_HolDictModel_gram_model
import Theorems.hex_70.hex_0f.Thm_GlobalTheory_HolDictModel_orthFr_x0Mat
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_HolDictModel_plOf_tauE
import Theorems.hex_ef.hex_c8.Thm_GlobalTheory_Member_Ctx_exists_isDict
import Theorems.hex_a4.hex_d5.Thm_GlobalTheory_Member_Inhab_exists_ctx_ok
import Theorems.hex_a3.hex_a5.Thm_GlobalTheory_Member_Inhab_iotaOK_at_lift
import Theorems.hex_0a.hex_93.Thm_GlobalTheory_Member_PrincLevel_finCong_mem_nhds
import Theorems.hex_c6.hex_3a.Thm_GlobalTheory_Member_finHom_herm_det
import Theorems.hex_f1.hex_49.Thm_GlobalTheory_Member_fr_orthonormal_unit
import Theorems.hex_ec.hex_77.Thm_GlobalTheory_Member_latHat_eq_hat_and_gram
import Theorems.hex_ba.hex_47.Thm_GlobalTheory_Member_mark_move
import Theorems.hex_6d.hex_fa.Thm_GlobalTheory_Member_mem_level_of_mark_of_frame_eq
import Theorems.hex_9d.hex_33.Thm_GlobalTheory_MemberModel_dict_eq_of_mark
import Theorems.hex_85.hex_9e.Thm_GlobalTheory_MemberModel_dict_invariant
import Theorems.hex_98.hex_39.Thm_GlobalTheory_MemberModel_dict_real_equivariant_onto
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_exists_coeff_containing
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.Member.PrincLevel
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
variable {D : D7}
end GlobalTheory.Member.PrincLevel
end
end
section
noncomputable section
namespace GlobalTheory.Member.PrincLevel
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
variable {D : D7}
end GlobalTheory.Member.PrincLevel
end
end
section
noncomputable section
namespace GlobalTheory.Member.PrincLevel
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
variable {D : D7}
end GlobalTheory.Member.PrincLevel
end
end
section
noncomputable section
namespace GlobalTheory.Member.PrincLevel
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
variable {D : D7}
end GlobalTheory.Member.PrincLevel
end
end
section
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
namespace GlobalTheory.MemberModel
theorem dictIsUnif_of_isDict : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (V : HSp D) (r : ℕ) (C : Ctx Xo c σ V r), C.OK → ∀ dict, C.IsDict dict → ∀ Kf : Subgroup (GA D V), IsLevelK V l.M Kf → DictIsUnif V dict Kf C.th C.hr := by
  intro D H Dw l Xo c σ V r C hC dict hd Kf hK
  obtain ⟨h1, h2, h3, -, -⟩ := dict_invariant D H Dw l Xo c σ V r C hC dict hd Kf hK
  obtain ⟨h4, h5⟩ := dict_real_equivariant_onto D H Dw l Xo c σ V r C hC dict hd
  refine ⟨h1, h2, ⟨fun k => C.fr 1 k, fun k => ⟨(GlobalTheory.Member.fr_orthonormal_unit D H Dw l Xo c σ V r C hC 1 k).2.1, hd.2 k⟩, h4⟩,
    h3, h5, ?_⟩
  rintro g g' ⟨δ, hδ, he⟩
  obtain ⟨γ, hγ, hf⟩ := hd.1 g
  obtain ⟨γ', hγ', hf'⟩ := hd.1 g'
  rw [he] at hγ' hf'
  dsimp only at hγ' hf'
  obtain ⟨γ₁, hγ₁, hm, hfr⟩ := (GlobalTheory.Member.mark_move D H Dw l Xo c σ V r C hC g _ γ hγ).2.2.2 δ hδ
  have hk := GlobalTheory.Member.mem_level_of_mark_of_frame_eq D H Dw l Xo c σ V r C hC Kf hK g g' _ _ _ hm hγ' (by rw [hfr, ← hf, hf'])
  refine ⟨γ'⁻¹ * (γ₁ * γ), mul_mem (inv_mem hγ'.1) hm.1, _, hk, ?_⟩
  group
end GlobalTheory.MemberModel
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HolDictModel
open GlobalTheory.HolDict
section Dict
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member
variable {D : D7}
theorem goodDict_of_ctx {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
    {σ : c.F →+* ℂ} {V : HSp D} (C : Ctx Xo c σ V V.rank) (hC : C.OK) {S : D.what₂.Tau → SPar} (M : DSModel V S)
    (hM : HolShape M) (hq : ∀ ρ, nNeg (M.ε ρ) = Dw.q) (w : D.what₂.Tau → Fin V.rank → ℤ) :
    ∃ θ dict Kf, IsLevelK V l.M Kf ∧
      GoodDict θ M w rfl C.M.X (fun _ τ => plOf 0 w τ.1) dict (fun _ => 1) (fun _ => 1) Kf := by
  have hΨ : ∀ k (τ : D.host.E →+* ℂ), τ ∈ (C.M.X k).Ψ ↔ ∃ ρ, τ = tauE D ρ := fun k τ => by
    rw [(hC.base.type k).2, hC.iota.rt, hC.iota.rt0, fix_iff]
  let C' : Ctx Xo c σ V V.rank := { C with x₀ := plOf 1 (x0Mat M) }
  have hC' : C'.OK := by
    refine ⟨hC.iota, hC.pos, hC.lA, hC.good, hC.base, hC.modelW, hC.inf, fun k τ hτ => ?_⟩
    obtain ⟨ρ, rfl⟩ := (hΨ k τ).1 hτ
    have hG : (C.M.X k).Gm = -V.gramᵀ := (hC.modelW k).1
    show ReciprocityTheory.ChartRestriction.G.FD.gram _ (C.M.X k).Gm (plOf 1 (x0Mat M) _) = diagonal fun a : Fin V.rank => ((sgn (C.M.X k).p0 (a : ℕ) : ℝ) : ℂ)
    rw [hG, plOf_tauE, gram_model, (orthFr_x0Mat M hM ρ).2, (hC.base.type k).1, hq, diagonal_neg, diagonal_transpose]
    simp
  obtain ⟨dict, hd⟩ := GlobalTheory.Member.Ctx.exists_isDict D H Dw l Xo c σ V _ C' hC'
  have hl : 0 < l.M := lt_of_lt_of_le (by norm_num) l.three_le
  have hK : IsLevelK V l.M (PrincLevel.levelGroup V l.M) := fun _ => Iff.rfl
  have hfr : ∀ h k (ρ : D.what₂.Tau) (τ : (C.M.X k).Ψ), τ.1 = tauE D ρ → mat (C'.fr h k) τ =
      Matrix.reindex (finCongr rfl) (finCongr rfl) (archM V (C.θ (tauE D ρ)) h * x0Mat M ρ) := by
    intro h k ρ τ hτ
    show Matrix.reindex (finCongr rfl) (finCongr rfl) (archM V (C.θ τ.1) h) * plOf 1 (x0Mat M) τ.1 = _
    rw [hτ, plOf_tauE]
    rfl
  refine ⟨fun ρ => C.θ (tauE D ρ), dict, _, hK,
    { inf := fun ρ => hC.inf _
      base := ⟨hΨ, fun k ρ => ((hC.base.type k).1).trans (hq ρ).symm, fun h => ?_⟩
      unif := ⟨C'.th, fun k τ => hC.inf _, GlobalTheory.MemberModel.dictIsUnif_of_isDict D H Dw l Xo c σ V _ C' hC' dict hd _ hK⟩
      model := hC.modelW
      muUnit := ⟨fun _ _ => (one_mul _).symm, fun _ => norm_one, fun _ _ => rfl,
        (GlobalTheory.MemberModel.dict_invariant D H Dw l Xo c σ V _ C' hC' dict hd _ hK).2.2.2.1⟩
      muCont := continuous_const
      chi := fun k γ _ => hC.base.chi k _ γ
      cNe := fun _ => one_ne_zero
      cBdd := ⟨1, fun _ => norm_one.le⟩
      fin := inferInstance
      levFin := fun k hk => hk.1
      levOpen := ?_
      muK := fun _ _ => rfl
      wt := ⟨0, fun _ _ => by simp, fun k ρ τ hτ a => by rw [hτ, plOf_tauE]; simp⟩ }⟩
  · obtain ⟨γ, hm, he⟩ := hd.1 h
    refine ⟨γ, hm.1, fun ρ τ hτ => ?_, fun u hu => ?_⟩
    · rw [he]
      exact hfr _ _ ρ τ hτ
    · have hm2 := (GlobalTheory.Member.mark_move D H Dw l Xo c σ V _ C' hC' h _ γ hm).2.2.1 u hu
      obtain ⟨δ, hδ, e⟩ := GlobalTheory.MemberModel.dict_eq_of_mark D H Dw l Xo c σ V _ C' hC' dict hd (h * u) _ γ hm2
      refine ⟨δ, hδ, _, e, fun ρ τ hτ => ?_⟩
      rw [mul_assoc γ h u]
      exact hfr _ _ ρ τ hτ
  · have : IsModuleTopology (AF D.host.F) (AF D.host.F ⊗[D.host.F] D.host.E) := ⟨rfl⟩
    have : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
    have : IsTopologicalRing (AF D.host.F ⊗[D.host.F] D.host.E) :=
      IsModuleTopology.isTopologicalRing (AF D.host.F) _
    have : IsTopologicalGroup (GA D V) :=
      inferInstanceAs (IsTopologicalGroup (HR (AF D.host.F) D.sp.cm.sig V.gram))
    let U : Subgroup (GA D V) :=
      { carrier := {k | FinCong V l.M k}
        one_mem' := PrincLevel.finCong_one V l.M
        mul_mem' := fun ha hb => PrincLevel.finCong_mul ha hb
        inv_mem' := fun ha => PrincLevel.finCong_inv ha }
    exact ⟨U, U.isOpen_of_mem_nhds (PrincLevel.finCong_mem_nhds V hl), fun k hk hf => ⟨hf, hk⟩⟩
end Dict
end GlobalTheory.HolDictModel
end
end
section
noncomputable section
namespace Formalism.L2.Pj
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
end Formalism.L2.Pj
end
end
section
noncomputable section
namespace GlobalTheory.Member.Inhab
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
theorem exists_ctx_ok_at_lift (D : D7) (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) :
    ∃ (l : Level (hostOfRecord D)) (Xo : Moduli (datumW D j hj) l) (c : Coeff l) (σ : c.F →+* ℂ)
      (C : Ctx Xo c σ (D.sp.W j) (D.sp.W j).rank), C.OK ∧ 3 ≤ (D.sp.W j).rank ∧ 0 < C.F.n ∧
        l.M = D.host.g 0 * D.host.g 1 := by
  have hm := D.R.m_add_three_le_k
  have hpq : 1 ≤ (datumW D j hj).p + (datumW D j hj).q := by
    show 1 ≤ (D.R.sigW j).1 + (D.R.sigW j).2
    simp only [Ranks.sigW]
    omega
  let l : Level (hostOfRecord D) := levelG D
  obtain ⟨Xo⟩ := GlobalTheory.Moduli.moduli_scheme_exists D.host.E (hostOfRecord D) (datumW D j hj) l hpq
  obtain ⟨c, -⟩ := GlobalTheory.exists_coeff_containing D.host.E (hostOfRecord D) l ∅ (by simp)
  obtain ⟨C, hC, -⟩ := exists_ctx_ok Xo c c.F.val.toRingHom (D.sp.W j) (iotaW D j) (iotaOK_at_lift D j hj) hpq
    (levelG_M D _).2 rfl
  refine ⟨l, Xo, c, _, C, hC, ?_, C.F.n_pos, (levelG_M D _).1⟩
  have := hC.base.rank
  change _ = (D.R.sigW j).1 + (D.R.sigW j).2 at this
  simp only [Ranks.sigW] at this
  omega
end GlobalTheory.Member.Inhab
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDictModel
open GlobalTheory.HolDict
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member
variable {D : D7}
theorem solution (j : ℕ) (hj : 1 ≤ j ∧ j ≤ D.R.m) (lam : Fin (D.sp.W j).rank → ℝ) (hl : Formalism.QuantumDeterminants.IsHCParam lam)
    (hσ : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (σ : Mt (D.sp.W j).rank → (H →L[ℂ] H)),
      IsDS (fun a => decide ((a : ℕ) < (D.R.sigW j).1)) lam σ) (w : D.what₂.Tau → Fin (D.sp.W j).rank → ℤ) :
    ∃ (S : D.what₂.Tau → SPar) (M : DSModel (D.sp.W j) S) (θ : InfFam D) (n : ℕ) (X : Fin n → Data D.host.E (D.sp.W j).rank)
      (la : ∀ k, Wt (X k).Ψ _) (dict : _) (Kf : Subgroup (GA D (D.sp.W j))), HolShape M ∧ (∀ ρ, M.lam ρ = lam) ∧ 0 < n ∧
        3 ≤ (D.sp.W j).rank ∧ IsLevelK (D.sp.W j) (D.host.g 0 * D.host.g 1) Kf ∧
        GoodDict θ M w rfl X la dict (fun _ => 1) (fun _ => 1) Kf := by
  obtain ⟨S, M, hM, hlam, hq⟩ := exists_holModel j hj lam hl hσ
  obtain ⟨l, Xo, c, σ, C, hC, h3, hn, hl⟩ := GlobalTheory.Member.Inhab.exists_ctx_ok_at_lift D j hj
  obtain ⟨θ, dict, Kf, hK, hG⟩ := goodDict_of_ctx C hC M hM hq w
  exact ⟨S, M, θ, _, _, _, dict, Kf, hM, hlam, hn, h3, hl ▸ hK, hG⟩
