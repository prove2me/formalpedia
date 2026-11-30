-- Prove2me | solution 1 for PositivityTheory.Xgp.t_c_fm_exists_flags_dualflag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:08:26.858149+00:00
-- url     : https://prove2.me/submissions/fd07a746-d81a-47ab-a8ff-6f880c90159f

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
import Theorems.hex_4d.hex_32.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_det_isUnit
import Theorems.hex_db.hex_c3.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_indep_colFrame
import Theorems.hex_b2.hex_91.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_step_le
import Theorems.hex_17.hex_0b.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_span_le
import Theorems.hex_e3.hex_86.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_map_colFrame
import Theorems.hex_40.hex_b9.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_isExtOver_mk
import Theorems.hex_41.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_pull_isFrameAt
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_0e.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_PB_omBundle_dualFrame
import Theorems.hex_f8.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_omBundle_isVB
import Theorems.hex_3c.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_map_genPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
namespace PositivityTheory.Xgp.c_fm_exists_flags_dualflag
section Pure
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}
end Pure
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
private theorem dual_lemma_4 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r : ℕ}
    (bO : Module.Basis (Fin r) Ω (Module.Dual Ω V)) (v : Fin r → V)
    (hv : ∀ a b, bO a (v b) = if a = b then 1 else 0) (P : Matrix (Fin r) (Fin r) Ω)
    (hPt : IsUnit Pᵀ.det) (a b : Fin r) :
    colFrame bO P a (colFrame v Pᵀ⁻¹ b) = if a = b then 1 else 0 := by
  have h1 := congrFun (congrFun (Matrix.mul_nonsing_inv _ hPt) a) b
  rw [Matrix.mul_apply, Matrix.one_apply] at h1
  rw [← h1]
  show (∑ d, P d a • bO d) (∑ c, Pᵀ⁻¹ c b • v c) = _
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, map_sum, map_smul, hv, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory.Xgp.c_fm_exists_flags_dualflag
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) (x : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S x) (τ : CMType H) (X' : Scheme.{0}) (G : Type) [Field G] [Algebra Ω G] (ξ' : Spec (CommRingCat.of G) ⟶ X') (pr : X' ⟶ 𝔐.X) (Li' : Type) [AddCommGroup Li'] [Module G Li'] (j : 𝔐.Li →+ Li') (bO : Module.Basis (Fin D.q) Ω (Module.Dual Ω (𝔐.Vgen (.inr τ)))) (v : Fin D.q → 𝔐.Vgen (.inr τ)) (u : Matrix (Fin D.q) (Fin D.q) G), IsExtOver (algebraMap Ω G) j → GlobalTheory.CompanionTheory.Ar.Dominates ξ' 𝔐.ξ pr (algebraMap Ω G) → (∀ a b, bO a (v b) = if a = b then 1 else 0) → (∀ a, u a a = 1) → (∀ a b, a < b → u a b = 0) → ((omBundle 𝔐 τ).pull ξ' pr (TensorProduct.mk Ω G (Module.Dual Ω (𝔐.Vgen (.inr τ))) 1).toAddMonoidHom).IsFlagVBOn Set.univ (fun k => ∑ l, u l k • TensorProduct.mk Ω G (Module.Dual Ω (𝔐.Vgen (.inr τ))) 1 (bO l)) → ((𝔐.V (.inr τ)).pull ξ' pr j).IsFlagVBOn Set.univ (fun k => colFrame (fun a => j (v a)) uᵀ⁻¹ k.rev) := by
  intro E _ _ _ H D l Xo cc Y S Ω _ K _ J x 𝔐 τ X' G _ _ ξ' pr Li' _ _ j bO v u hj hdom hv hu1 hu0 hflag
  have hmk := isExtOver_mk Ω G (Module.Dual Ω (𝔐.Vgen (.inr τ)))
  set mk := (TensorProduct.mk Ω G (Module.Dual Ω (𝔐.Vgen (.inr τ))) 1).toAddMonoidHom with hmkdef
  have hc : LinearIndependent G (fun l => mk (bO l)) := hmk.2 _ bO bO.linearIndependent
  have hu : IsUnit u.det := by
    rw [Matrix.det_of_lowerTriangular u (fun _ _ hab => hu0 _ _ hab)]
    simp [hu1]
  have hw : LinearIndependent G (fun a => j (v a)) := by
    apply hj.2
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have h0 : ∑ b, g b • v b = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using hg
    have h2 := congrArg (bO a) h0
    simpa [map_sum, hv] using h2
  intro p _
  have hp : ∀ q' : Cpt ξ', genPt 𝔐.ξ ⤳ pr q'.1 := fun q' => by
    have h1 := q'.2.map pr.continuous
    rwa [RegAtDom.map_genPt hdom] at h1
  obtain ⟨U, hpU, b, hbflag, hbframe⟩ := hflag p trivial
  obtain ⟨U0, hU0, φ, -, hφframe⟩ := omBundle_isVB 𝔐 τ ⟨pr p.1, hp p⟩ trivial
  let Bg := bO.baseChange G
  let F : Matrix (Fin D.q) (Fin D.q) G := fun a k => Bg.repr (b k) a
  have hbF : b = colFrame (fun l => mk (bO l)) F := by
    funext k
    conv_lhs => rw [← Bg.sum_repr (b k)]
    simp only [colFrame, F, Bg, Module.Basis.baseChange_apply]
    rfl
  have hbind : LinearIndependent G b := (hbframe p trivial hpU).1
  have hF : IsUnit F.det := det_isUnit (hbF ▸ hbind)
  let P : Matrix (Fin D.q) (Fin D.q) Ω := fun a k => bO.repr (φ k) a
  have hφP : φ = colFrame bO P := by
    funext k
    exact (bO.sum_repr (φ k)).symm
  have hφind : LinearIndependent Ω φ := (hφframe _ trivial hU0).1
  have hP : IsUnit P.det := det_isUnit (hφP ▸ hφind)
  have hPt : IsUnit Pᵀ.det := by rwa [Matrix.det_transpose]
  let Q := Pᵀ⁻¹
  let v' : Fin D.q → 𝔐.Vgen (.inr τ) := colFrame v Q
  have hdual : ∀ a b, φ a (v' b) = if a = b then 1 else 0 := by
    intro a b
    rw [hφP]
    exact dual_lemma_4 bO v hv P hPt a b
  let Pm := P.map (algebraMap Ω G)
  have hmkφ : (fun k => mk (φ k)) = colFrame (fun l => mk (bO l)) Pm := by
    rw [hφP]
    exact map_colFrame hmk.1 bO P
  have hQm : Q.map (algebraMap Ω G) = Pmᵀ⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    show (P.map (algebraMap Ω G))ᵀ * (Pᵀ⁻¹).map (algebraMap Ω G) = 1
    rw [← Matrix.transpose_map, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hPt,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hjv' : (fun k => j (v' k : 𝔐.Li)) = colFrame (fun a => j (v a)) Pmᵀ⁻¹ := by
    rw [← hQm]
    exact map_colFrame (j := j.comp (𝔐.Vgen (.inr τ)).subtype.toAddMonoidHom) (fun a e => hj.1 a e) v Q
  have hPm : IsUnit Pm.det := by
    have h1 : LinearIndependent G (fun k => mk (φ k)) := hmk.2 _ φ hφind
    rw [hmkφ] at h1
    exact det_isUnit h1
  refine ⟨U ⊓ pr ⁻¹ᵁ U0, ⟨hpU, hU0⟩, fun k => colFrame (fun a => j (v a)) Fᵀ⁻¹ k.rev, ?_, ?_⟩
  · have h1 : ∀ i, flagStep G (colFrame (fun l => mk (bO l)) u) i
        = flagStep G (colFrame (fun l => mk (bO l)) F) i := fun i => by
      rw [← hbF]
      exact (hbflag i).symm
    intro i
    exact le_antisymm (step_le hc _ hF hu h1 i) (step_le hc _ hu hF (fun i => (h1 i).symm) i)
  · rintro q' - ⟨hq'U, hq'U0⟩
    have hφq := hφframe ⟨pr q'.1, hp q'⟩ trivial hq'U0
    have hVq := (omBundle_dualFrame 𝔐 τ _ hφq).2 v' hdual
    have hpV := FlagPull.pull_isFrameAt hdom hj q' (hp q') hVq
    have hpO := FlagPull.pull_isFrameAt hdom hmk q' (hp q') hφq
    have hbq := hbframe q' trivial hq'U
    have hspan : Submodule.span (regAt ξ' q') (Set.range (colFrame (fun l => mk (bO l)) Pm))
        = Submodule.span (regAt ξ' q') (Set.range (colFrame (fun l => mk (bO l)) F)) := by
      rw [← hmkφ, ← hbF]
      exact hpO.2.symm.trans hbq.2
    refine ⟨?_, ?_⟩
    · have hind := indep_colFrame hw (F := Fᵀ⁻¹)
        (Matrix.isUnit_nonsing_inv_det _ (by rwa [Matrix.det_transpose]))
      exact hind.comp Fin.rev Fin.rev_injective
    · rw [hpV.2, hjv']
      have hr : Set.range (fun (k : Fin D.q) => colFrame (fun a => j (v a)) Fᵀ⁻¹ k.rev)
          = Set.range (colFrame (fun a => j (v a)) Fᵀ⁻¹) := Fin.rev_surjective.range_comp (colFrame (fun a => j (v a)) Fᵀ⁻¹)
      rw [hr]
      exact le_antisymm (span_le hc _ _ hPm hF hspan.symm) (span_le hc _ _ hF hPm hspan)
end PositivityTheory.Xgp
