-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisCore.wall_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:55.500546+00:00
-- url     : https://prove2.me/submissions/0d7aafae-e894-4799-bfde-890cff3c7c73

import Mathlib
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_c6.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrincipalIdentityAssembly
import Theorems.hex_c9.hex_08.Thm_GlobalTheory_CompanionTheory_EisCore_avg_const_mul
import Theorems.hex_27.hex_91.Thm_GlobalTheory_CompanionTheory_EisCore_eis_const_smul
import Theorems.hex_53.hex_a1.Thm_GlobalTheory_CompanionTheory_EisCore_eis_add_ht
import Theorems.hex_25.hex_a9.Thm_GlobalTheory_CompanionTheory_EisCore_conv_add_ht
import Theorems.hex_35.hex_76.Thm_GlobalTheory_CompanionTheory_EisCore_polyEnt_mul_modPow
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_CompanionTheory_EisCore_polyFam_of
import Theorems.hex_71.hex_ec.Thm_GlobalTheory_CompanionTheory_EisCore_leftFam_of
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_34.hex_17.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_mem_schwartzBruhatPi
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_c2.hex_20.Thm_GroundTheory_Automorphic_GodementSection_modPow_ne_zero
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis PositivityTheory.RgEis.MG GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisCore
namespace GlobalTheory.CompanionTheory.EisCore
theorem _root_.solution : EpMain → DGood → Master → SideOf → Term → ZetaK → SideUnfold → SideConv → ZetaOne → Core := by
  intro hEp hDG hMa hSO hTe hZK hSU hSC hZ1 G _ _ _ _ _ W _ _ _ K ρ hK hρ _ _ μ hμ hP k _ _ ι _ _ π Γ i₀ i₁ ω d c η η' l hM
    Ψ Ψ₁ φ L J hΨ hΨ₁ hzt hne hL hJ
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨V, hV, hEk⟩ := hEp k
  obtain ⟨F, F', hF, hF', hFE, hval⟩ := hEk ι Ψ ω hΨ hM.sq
  obtain ⟨hS, hS', htr, hdet⟩ := hSO G K hK k ι π Γ i₀ i₁ ω d c η η' l hM
  obtain ⟨a₁, ha₁, ha₁eq⟩ := hZ1 k Ψ₁ ω hΨ₁ hM.sq
  have hΨh : GJMatrix.adelicFourierPi k Ψ ∈ GJMatrix.schwartzBruhatPi k ι :=
    GJMatrix.adelicFourierPi_mem_schwartzBruhatPi hΨ
  generalize hΨhd : GJMatrix.adelicFourierPi k Ψ = Ψh at hF' hval hΨh
  generalize hd' : (fun i => (d i)⁻¹ : ι → IdeleGroup k) = d' at hS' htr
  have hpar' : IsPar Γ K ((stab 𝔸[k] {i₁}ᶜ).comap π) c := hM.par'
  obtain ⟨Nr, hNr⟩ : ∃ Nr : ℝ, Nr = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  have hN2 : (2 : ℝ) ≤ Nr := by rw [hNr]; exact_mod_cast hM.two
  have hcast : ((Fintype.card ι : ℕ) : ℂ) = (Nr : ℂ) := by rw [hNr]; simp
  rw [← hNr]
  simp only [hcast] at hFE hval
  have hFeq : ∀ z : ℂ, Nr < z.re → ∀ m, F z m = z * (z - Nr) * epstein Ψ ω z m := fun z hz m => by
    rw [hF.eq z (hNr ▸ hz) m, hcast]
  have hF'eq : ∀ z : ℂ, Nr < z.re → ∀ m, F' z m = z * (z - Nr) * epstein Ψh ω z m := fun z hz m => by
    rw [hF'.eq z (hNr ▸ hz) m, hcast]
  have hlK : ∀ g (κ : K), l (g * κ) = l g := fun g κ => hM.htl.right g κ κ.2
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = (ω.toIdele (d i₀) : ℂ) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact Circle.coe_ne_zero _
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = modPow (Matrix.GeneralLinearGroup.det (dgl d)) 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = (ω.toIdele (d' i₁) : ℂ) := ⟨_, rfl⟩
  let a : ℂ → ℂ := fun z => u * modPow (d i₀) z * a₁ z
  let Φ : ℂ → G → ℂ := fun z g => F z (π g * dgl d)
  let ζ : ℂ → K → ℂ := fun z κ => -A * ((Nr : ℂ) - z) * B * modPow (d' i₁) ((Nr : ℂ) - z) *
    zt (tInv.comp π) d' i₁ Ψh ω ((Nr : ℂ) - z) κ
  have hPE : PolyEnt a := polyEnt_mul_modPow u (d i₀) ha₁
  have hPF : PolyFam Φ := polyFam_of hM.cont hF (dgl d)
  obtain ⟨hz1, hz2, hz3⟩ := hZK G K hK k ι (tInv.comp π) Γ ((stab 𝔸[k] {i₁}ᶜ).comap π) i₁ ω d' c η' hS' Ψh hΨh
  have hLF : LeftFam ζ := leftFam_of (d' i₁) A B (by linarith) hz1 hz2 hz3
  have hLaw : ∀ z, Law K ((stab 𝔸[k] {i₁}ᶜ).comap π) c (ζ z) := fun z r κ hr => by
    have := (hTe G K hK k ι (tInv.comp π) Γ ((stab 𝔸[k] {i₁}ᶜ).comap π) i₁ ω d' c η' hS').2 Ψh ((Nr : ℂ) - z)
    have h2 : zt (tInv.comp π) d' i₁ Ψh ω ((Nr : ℂ) - z) ((r * κ : K) : G) = c r * zt (tInv.comp π) d' i₁ Ψh ω ((Nr : ℂ) - z) (κ : G) := this.2.1 r κ hr
    show _ * zt _ _ _ _ _ _ ((r * κ : K) : G) = c r * (_ * zt _ _ _ _ _ _ (κ : G))
    rw [h2]; ring
  have hconvR : ∀ x : ℝ, Nr < x → Conv Γ ((stab 𝔸[k] {i₀}).comap π) fun g => x * η g := fun x hx =>
    hSC G K hK k ι π Γ ((stab 𝔸[k] {i₀}).comap π) i₀ ω d c η hS x (hNr ▸ hx)
  have hconvL : ∀ x : ℝ, x < -Nr → Conv Γ ((stab 𝔸[k] {i₁}ᶜ).comap π) fun g => (l g + Nr * η' g) - x * η' g := fun x hx => by
    have h := conv_add_ht hM.htl (hSC G K hK k ι (tInv.comp π) Γ ((stab 𝔸[k] {i₁}ᶜ).comap π) i₁ ω d' c η' hS' (Nr - x) (by rw [← hNr]; linarith))
    convert h using 2
    ring
  obtain ⟨z₀, hz₀, ht₀⟩ := hne
  rw [← hNr] at hz₀
  have hne' : ∃ z, z ≠ (Nr : ℂ) ∧ a z ≠ 0 := by
    refine ⟨z₀, fun h => ?_, ?_⟩
    · rw [h, Complex.ofReal_re] at hz₀; exact lt_irrefl _ hz₀
    · have hre : 1 < z₀.re := by linarith
      have n0 : z₀ ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
      have n1 : z₀ - 1 ≠ 0 := fun h => by
        rw [sub_eq_zero] at h; rw [h] at hre; simp at hre
      show u * modPow (d i₀) z₀ * a₁ z₀ ≠ 0
      rw [ha₁eq z₀ hre]
      exact mul_ne_zero (mul_ne_zero hu0 (modPow_ne_zero _ _)) (mul_ne_zero (mul_ne_zero n0 n1) ht₀)
  have hRight : ∀ z : ℂ, Nr < z.re → ∀ g (w : L), (z - 1) • avg μ ρ (fun κ => Φ z (g * κ)) (J w) =
      ((z - Nr) * a z) • eis Γ K ((stab 𝔸[k] {i₀}).comap π) c ρ (fun x => z * η x) g w := by
    intro z hz g w
    have hre : 1 < z.re := by linarith
    have e1 : (fun κ : K => Φ z (g * κ)) = fun κ : K => (z * (z - Nr)) * epstein Ψ ω z (π (g * κ) * dgl d) :=
      funext fun κ => hFeq z hz _
    have hU := hSU G W K ρ hK hρ μ hμ hP k ι π Γ ((stab 𝔸[k] {i₀}).comap π) i₀ ω d c η hS Ψ hΨ z (hNr ▸ hz) g (J w)
    have e2 : (fun κ : K => zt π d i₀ Ψ ω z κ) = fun κ => tate Ψ₁ ω z * φ κ := funext (hzt z)
    rw [e2, avg_const_mul, ContinuousLinearMap.smul_apply, hJ, eis_const_smul, ← hu] at hU
    rw [e1, avg_const_mul, ContinuousLinearMap.smul_apply, hU]
    simp only [smul_smul]
    congr 1
    show _ = (z - Nr) * (u * modPow (d i₀) z * a₁ z)
    rw [ha₁eq z hre]; ring
  have hLeft : ∀ z : ℂ, z.re < -Nr → ∀ g (w : W), avg μ ρ (fun κ => Φ z (g * κ)) w =
      z • eis Γ K ((stab 𝔸[k] {i₁}ᶜ).comap π) c ρ (fun x => ((l x + Nr * η' x : ℝ) : ℂ) - z * η' x) g (avg μ ρ (ζ z) w) := by
    intro z hz g w
    have hs : Nr < ((Nr : ℂ) - z).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    have e1 : (fun κ : K => Φ z (g * κ)) = fun κ : K => (Complex.exp (l g) * A * (((Nr : ℂ) - z) * (-z))) *
        epstein Ψh ω ((Nr : ℂ) - z) ((tInv.comp π) (g * κ) * dgl d') := by
      funext κ
      show F z (π (g * κ : G) * dgl d) = _
      rw [hFE, hdet, htr, hF'eq _ hs, hlK, ← hA]
      ring
    have hU := hSU G W K ρ hK hρ μ hμ hP k ι (tInv.comp π) Γ ((stab 𝔸[k] {i₁}ᶜ).comap π) i₁ ω d' c η' hS' Ψh hΨh ((Nr : ℂ) - z) (hNr ▸ hs) g w
    have e2 : (fun x => ((l x + Nr * η' x : ℝ) : ℂ) - z * η' x) = fun x => (l x : ℂ) + ((Nr : ℂ) - z) * η' x := by
      funext x; push_cast; ring
    have e3 : ζ z = fun κ : K => (-A * ((Nr : ℂ) - z) * B * modPow (d' i₁) ((Nr : ℂ) - z)) *
        zt (tInv.comp π) d' i₁ Ψh ω ((Nr : ℂ) - z) κ := rfl
    rw [e1, avg_const_mul, ContinuousLinearMap.smul_apply, hU, e2, eis_add_ht hM.htl, e3, avg_const_mul,
      ContinuousLinearMap.smul_apply, eis_const_smul, ← hB]
    simp only [smul_smul]
    congr 1
    ring
  obtain ⟨Op, H, hWall, hH, O, hO, hOp⟩ := hMa G W K ρ hK hρ μ hμ hP Γ ((stab 𝔸[k] {i₀}).comap π) ((stab 𝔸[k] {i₁}ᶜ).comap π) c η η' (fun g => l g + Nr * η' g) L J Nr Nr Φ a ζ
    hpar' hL (by linarith) hconvR hconvL hPF hPE hne' hLF hLaw hRight hLeft
  refine ⟨Nr, fun z => (z - Nr) * (Complex.exp (z ^ 2) * a z), Op, H, hWall,
    ⟨fun z => Complex.exp (z ^ 2) * a z, (hDG a Nr hPE).1, fun z => rfl, fun ht => ?_⟩, ⟨O, hO, hOp⟩, fun hω => ?_⟩
  · have hre : 1 < ((Nr : ℂ)).re := by rw [Complex.ofReal_re]; linarith
    have n0 : (Nr : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; linarith
    have n1 : (Nr : ℂ) - 1 ≠ 0 := by
      have : (Nr - 1 : ℝ) ≠ 0 := by linarith
      exact_mod_cast this
    show Complex.exp ((Nr : ℂ) ^ 2) * (u * modPow (d i₀) Nr * a₁ Nr) ≠ 0
    rw [ha₁eq _ hre]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero hu0 (modPow_ne_zero _ _))
      (mul_ne_zero (mul_ne_zero n0 n1) ht))
  · have hv := hval hω
    have hav : ∀ (C : ℂ), avg μ ρ (fun _ : K => C) = C • avg μ ρ (fun _ => 1) := fun C => by
      have := avg_const_mul μ ρ C (fun _ => 1)
      simpa using this
    refine ⟨⟨-(Nr * V), ?_, fun g w => ?_⟩, ⟨Complex.exp ((Nr : ℂ) ^ 2) * ((Nr : ℂ) - 1) * (Nr * V * A * Ψh 0), fun g w => ?_⟩⟩
    · have : (Nr : ℂ) * V ≠ 0 := by
        have h1 : Nr * V ≠ 0 := by
          have := mul_pos (by linarith : (0 : ℝ) < Nr) hV
          exact this.ne'
        exact_mod_cast h1
      exact neg_ne_zero.2 this
    · rw [hH]
      have e1 : (fun κ : K => Φ 0 (g * κ)) = fun _ => (Nr : ℂ) * V * Ψ 0 := funext fun κ => (hv _).1
      rw [e1, hav, ContinuousLinearMap.smul_apply, smul_smul]
      congr 1
      simp
    · rw [hH]
      have e1 : (fun κ : K => Φ Nr (g * κ)) = fun _ => (Nr : ℂ) * V * (Complex.exp (l g) * A) * Ψh 0 := funext fun κ => by
        show F Nr (π (g * κ : G) * dgl d) = _
        rw [(hv _).2, hdet, hlK, ← hA]
      rw [e1, hav, ContinuousLinearMap.smul_apply, smul_smul]
      congr 1
      ring
end GlobalTheory.CompanionTheory.EisCore
