-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.famExp_of_inverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:59.061329+00:00
-- url     : https://prove2.me/submissions/a4445f96-7740-461d-a558-e218f59c4fe6

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
import Theorems.hex_8f.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_precomp
import Theorems.hex_97.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_congr
import Theorems.hex_fa.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isDerivAt0_of_reparam
import Theorems.hex_bd.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_family_isHolTo
import Theorems.hex_73.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_iter_zero
import Theorems.hex_cc.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Flat_existsUnique_extension_of_ball
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_zero
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {g n : ℕ}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)} {b₀ : Fin n → ℂ}
variable {V : G.left.Opens} {t : Fin g → Γ(G.left, V)} {N : ℕ} {f : Fin N → Γ(G.left, V)} {ε δ ρ : ℝ}
  {Ψ : ∀ b : Fin n → ℂ, (Fin g → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G)}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
theorem _root_.solution (M : LieModel G (𝟙 (Sp R)) (Fin g → R)) (hρ : 0 < ρ) (hρε : ρ ≤ ε) (hρδ : ρ ≤ δ)
    (hΨ : IsHolTo (ball b₀ ε ×ˢ ball (0 : Fin g → ℂ) ε) (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (Ψ bz.1 bz.2).left))
    (hder : ∀ b ∈ ball b₀ ε, ∀ a : Fin g, IsDerivAt0 (fun z => (Ψ b z).left) (Pi.single a 1)
      (spMap (dualMap (ψ b)) ≫ (M.pt (Pi.single a 1)).left))
    (hV : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, ⊤ ≤ (Ψ b z).left ⁻¹ᵁ V)
    (ht : ∀ b ∈ ball b₀ ε, ∀ z ∈ ball (0 : Fin g → ℂ) ε, coord V t (Ψ b z) = z)
    (hret : ∀ b ∈ ball b₀ δ, ∀ x : Over.mk (spMap (ψ b)) ⟶ G, ⊤ ≤ x.left ⁻¹ᵁ V →
      (∀ j, ‖valAt' x.left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ) →
      coord V t x ∈ ball (0 : Fin g → ℂ) ε ∧ x = Ψ b (coord V t x))
    (L Λ : (Fin n → ℂ) × (Fin g → ℂ) → (Fin g → ℂ))
    (hA : ∀ b ∈ ball b₀ ρ, ∀ z ∈ ball (0 : Fin g → ℂ) ρ, Λ (b, z) ∈ ball (0 : Fin g → ℂ) ε ∧ L (b, Λ (b, z)) = z ∧
      Λ (b, L (b, z)) = z ∧ AnalyticAt ℂ Λ (b, z) ∧ AnalyticAt ℂ L (b, z))
    (hB : ∀ b ∈ ball b₀ ρ, L (b, 0) = 0 ∧ Λ (b, 0) = 0 ∧
      HasFDerivAt (fun z => Λ (b, z)) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) 0 ∧
      ∀ j, ‖valAt' (Ψ b 0).left V (f j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ)
    (hC : ∀ b ∈ ball b₀ ρ, ∀ z ∈ ball (0 : Fin g → ℂ) ρ, ∀ w ∈ ball (0 : Fin g → ℂ) ρ, z + w ∈ ball (0 : Fin g → ℂ) ρ →
      Ψ b (Λ (b, z + w)) = Ψ b (Λ (b, z)) * Ψ b (Λ (b, w))) :
    Nonempty (FamExp G M (ball b₀ ρ) ψ) := by
  classical
  have hε : 0 < ε := hρ.trans_le hρε
  have h0ε : (0 : Fin g → ℂ) ∈ ball (0 : Fin g → ℂ) ε := mem_ball_self hε
  have h0ρ : (0 : Fin g → ℂ) ∈ ball (0 : Fin g → ℂ) ρ := mem_ball_self hρ
  have hext := fun (b : Fin n → ℂ) (hb : b ∈ ball b₀ ρ) =>
    existsUnique_extension_of_ball g (Over.mk (spMap (ψ b)) ⟶ G) ρ hρ (fun z => Ψ b (Λ (b, z)))
      (fun z hz w hw hzw => hC b hb z hz w hw hzw)
  let ex : ∀ b : Fin n → ℂ, (Fin g → ℂ) → (Over.mk (spMap (ψ b)) ⟶ G) :=
    fun b => if hb : b ∈ ball b₀ ρ then (hext b hb).choose else fun _ => 1
  have hexa : ∀ b ∈ ball b₀ ρ, (∀ z w, ex b (z + w) = ex b z * ex b w) ∧
      ∀ z ∈ ball (0 : Fin g → ℂ) ρ, ex b z = Ψ b (Λ (b, z)) := by
    intro b hb
    simp only [ex, dif_pos hb]
    exact (hext b hb).choose_spec.1
  have hBo : IsOpen (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) ρ) := isOpen_ball.prod isOpen_ball
  have hΛd : DifferentiableOn ℂ Λ (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) ρ) := fun p hp =>
    (hA p.1 hp.1 p.2 hp.2).2.2.2.1.differentiableAt.differentiableWithinAt
  have hbase : IsHolTo (ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) ρ)
      (fun bz : (Fin n → ℂ) × (Fin g → ℂ) => (ex bz.1 bz.2).left) := by
    refine isHolTo_congr (isHolTo_precomp hΨ hBo (φ := fun p => (p.1, Λ p))
      (differentiableOn_fst.prodMk hΛd) fun p hp => ⟨ball_subset_ball hρε hp.1, ?_⟩) fun p hp => ?_
    · exact (hA p.1 hp.1 p.2 hp.2).1
    · rw [(hexa p.1 hp.1).2 p.2 hp.2]
  refine ⟨{ ex := ex, add := fun b hb z w => (hexa b hb).1 z w,
            hol := family_isHolTo hρ ex (fun b hb => (hexa b hb).1) hbase, diff := ?_, log := ?_ }⟩
  · intro b hb a
    have hb' := ball_subset_ball hρε hb
    refine isDerivAt0_of_reparam (hder b hb' a) (hB b hb).2.2.1 (hB b hb).2.1 ?_ ?_
    · filter_upwards [ball_mem_nhds (0 : Fin g → ℂ) hρ] with z hz
      rw [(hexa b hb).2 z hz]
    · intro U f' hU
      have hs : IsHolTo (ball (0 : Fin g → ℂ) ε) (fun z => (Ψ b z).left) :=
        isHolTo_precomp hΨ isOpen_ball (φ := fun z => (b, z)) (by fun_prop) fun z hz => ⟨hb', hz⟩
      exact (hs U f').2.differentiableAt ((hs U f').1.mem_nhds ⟨h0ε, hU⟩)
  · intro b₁ hb₁
    have hb₁' := ball_subset_ball hρε hb₁
    have hex0 : ex b₁ 0 = Ψ b₁ 0 := by rw [(hexa _ hb₁).2 0 h0ρ, (hB _ hb₁).2.1]
    let πL : ((Fin n → ℂ) × (Fin (g + N) → ℂ)) →L[ℂ] ((Fin n → ℂ) × (Fin g → ℂ)) :=
      (ContinuousLinearMap.fst ℂ _ _).prod
        ((ContinuousLinearMap.pi fun a : Fin g => ContinuousLinearMap.proj (Fin.castAdd N a)) ∘L
          (ContinuousLinearMap.snd ℂ _ _))
    set y₁ : Fin (g + N) → ℂ := fun j => valAt' (ex b₁ 0).left V (Fin.append t f j) with hy₁
    have hy1 : (fun a => y₁ (Fin.castAdd N a)) = 0 := by
      funext a
      simp only [hy₁, Fin.append_left, hex0]
      exact congrFun (ht _ hb₁' 0 h0ε) a
    have hy2 : ∀ j, y₁ (Fin.natAdd g j) = valAt' (Ψ b₁ 0).left V (f j) := by
      intro j
      simp only [hy₁, Fin.append_right, hex0]
    have hπ : πL (b₁, y₁) = (b₁, 0) := by
      change ((b₁, fun a => y₁ (Fin.castAdd N a)) : (Fin n → ℂ) × (Fin g → ℂ)) = (b₁, 0)
      rw [hy1]
    have hLan : AnalyticAt ℂ L (b₁, 0) := (hA b₁ hb₁ 0 h0ρ).2.2.2.2
    have hn : ball b₀ ρ ×ˢ ball (0 : Fin g → ℂ) ρ ∈ 𝓝 ((b₁, 0) : (Fin n → ℂ) × (Fin g → ℂ)) :=
      hBo.mem_nhds ⟨hb₁, h0ρ⟩
    refine ⟨V, g + N, Fin.append t f, fun p => L (p.1, fun a => p.2 (Fin.castAdd N a)), ?_, ?_, ?_, ?_⟩
    · rw [hex0]
      exact hV b₁ hb₁' 0 h0ε
    · have h1 : AnalyticAt ℂ L (πL (b₁, y₁)) := by rw [hπ]; exact hLan
      exact AnalyticAt.comp h1 (πL.analyticAt _)
    · filter_upwards [hn] with bz hbz
      have hs := hA bz.1 hbz.1 bz.2 hbz.2
      have e1 := (hexa _ hbz.1).2 _ hbz.2
      have e2 : (fun a => valAt' (ex bz.1 bz.2).left V (Fin.append t f (Fin.castAdd N a))) = Λ (bz.1, bz.2) := by
        simp only [Fin.append_left, e1]
        exact ht _ (ball_subset_ball hρε hbz.1) _ hs.1
      change L (bz.1, fun a => valAt' (ex bz.1 bz.2).left V (Fin.append t f (Fin.castAdd N a))) = bz.2
      rw [e2]
      exact hs.2.1
    · have hev1 : ∀ᶠ q in 𝓝 ((b₁, 0) : (Fin n → ℂ) × (Fin g → ℂ)),
          q.1 ∈ ball b₀ ρ ∧ q.2 ∈ ball (0 : Fin g → ℂ) ρ ∧ L q ∈ ball (0 : Fin g → ℂ) ρ := by
        have hc := hLan.continuousAt.tendsto
        rw [(hB b₁ hb₁).1] at hc
        filter_upwards [hn, hc.eventually (ball_mem_nhds (0 : Fin g → ℂ) hρ)] with q h1 h2
        exact ⟨h1.1, h1.2, h2⟩
      have hπt : Tendsto πL (𝓝 (b₁, y₁)) (𝓝 (b₁, 0)) := by
        have := πL.continuous.tendsto (b₁, y₁)
        rwa [hπ] at this
      have hev2 : ∀ᶠ p : (Fin n → ℂ) × (Fin (g + N) → ℂ) in 𝓝 (b₁, y₁), ∀ j,
          ‖p.2 (Fin.natAdd g j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ := by
        refine eventually_all.2 fun j => ?_
        have hcont : Continuous (fun p : (Fin n → ℂ) × (Fin (g + N) → ℂ) =>
            ‖p.2 (Fin.natAdd g j) - valAt' (Ψ b₀ 0).left V (f j)‖) := by fun_prop
        have hlt : ‖y₁ (Fin.natAdd g j) - valAt' (Ψ b₀ 0).left V (f j)‖ < δ := by
          rw [hy2]
          exact (hB b₁ hb₁).2.2.2 j
        exact (hcont.tendsto (b₁, y₁)).eventually (Iio_mem_nhds hlt)
      filter_upwards [hπt.eventually hev1, hev2] with p h1 h2 x hxV hxf
      obtain ⟨hpb, hps, hpL⟩ := h1
      have hpb' : p.1 ∈ ball b₀ ρ := hpb
      have hps' : (fun a => p.2 (Fin.castAdd N a)) ∈ ball (0 : Fin g → ℂ) ρ := hps
      have hpL' : L (p.1, fun a => p.2 (Fin.castAdd N a)) ∈ ball (0 : Fin g → ℂ) ρ := hpL
      have hT : coord V t x = fun a => p.2 (Fin.castAdd N a) := by
        funext a
        have := hxf (Fin.castAdd N a)
        rw [Fin.append_left] at this
        exact this
      have hf : ∀ j, valAt' x.left V (f j) = p.2 (Fin.natAdd g j) := by
        intro j
        have := hxf (Fin.natAdd g j)
        rw [Fin.append_right] at this
        exact this
      have hx := (hret p.1 (ball_subset_ball hρδ hpb') x hxV (fun j => by rw [hf]; exact h2 j)).2
      rw [hT] at hx
      refine hx.trans ?_
      change Ψ p.1 (fun a => p.2 (Fin.castAdd N a)) = ex p.1 (L (p.1, fun a => p.2 (Fin.castAdd N a)))
      rw [(hexa p.1 hpb').2 _ hpL', (hA p.1 hpb' _ hps').2.2.1]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
