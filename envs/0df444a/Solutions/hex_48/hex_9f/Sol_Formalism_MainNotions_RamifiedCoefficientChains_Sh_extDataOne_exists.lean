-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.extDataOne_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:02:12.606247+00:00
-- url     : https://prove2.me/submissions/dfe9139f-b942-43dc-a98e-0baa7013294f

import Definitions.hex_01.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusMemPullbackOfInvariant
import Definitions.hex_5e.hex_4d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtDataOneMapSmulO
import Theorems.hex_0b.hex_85.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne____cancel_782a0644ce35
import Theorems.hex_44.hex_a2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne_Qqp
import Theorems.hex_f6.hex_24.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_extDataOne_mem_Nl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1c.hex_f2.Thm_Formalism_MainNotions_LiftingTheory_finrank_eq_one_case_A
import Theorems.hex_68.hex_c9.Thm_Formalism_MainNotions_LiftingTheory_gammaA_letter_idempotent
import Theorems.hex_c5.hex_7a.Thm_Formalism_MainNotions_LiftingTheory_gammaD_semilinear
import Theorems.hex_4d.hex_5c.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_N
import Theorems.hex_18.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_fix
import Theorems.hex_a7.hex_9a.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_inv
import Theorems.hex_84.hex_89.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_map
import Theorems.hex_ed.hex_34.Thm_Formalism_MainNotions_LiftingTheory_lifta_avg_smul
import Theorems.hex_bb.hex_a1.Thm_Formalism_MainNotions_LiftingTheory_lifta_ring_of
import Theorems.hex_32.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_liftb_map_smul
import Theorems.hex_24.hex_0e.Thm_Formalism_MainNotions_LiftingTheory_liftb_mem_Z1D
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses
import Theorems.hex_9a.hex_9b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_basis_vector_eq_zero_or_torsionFree
import Theorems.hex_97.hex_57.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_eq_zero_of_natCast_pow_mul
import Theorems.hex_ff.hex_a0.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_frobeniusA_natCast_pow
import Theorems.hex_ee.hex_1c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_frobenius_idempotent_shift
import Theorems.hex_98.hex_d6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_gammaA_natCast_pow
import Theorems.hex_ad.hex_c5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_gammaD_idempotent_smul
import Theorems.hex_4f.hex_fe.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_idempotent_smul_smul
import Theorems.hex_13.hex_c9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_natCast_pow_smul_eq_algebra
import Theorems.hex_ab.hex_54.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_pullback_span_of_exact
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_2f.hex_2f.Thm_P2M_Formalism_MainNotions_LiftingTheory_lifta_mem_Z1D__35f357a5c68d
import Theorems.hex_d0.hex_5e.Thm_P2M_Formalism_MainNotions_LiftingTheory_wmap__A_letE_5f789c8b3736
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.LiftingTheory Formalism.MainNotions.CrystallineLiftingInputs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh
theorem _root_.solution [NeZero n] (W : LocWach PD LL O v n)
    (hH : Formalism.MainNotions.ElementDenominator.coreHerrExtΔ W) (hExt : liftb_HExt W) (hOne : liftb_HOne W)
    (hEx : ∀ (T₀ T₁ T₂ : LocLat G Qp LL O) (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L),
      IsSESLat (Qp := Qp) (O := O) ι π → Function.Injective (W.map ι) ∧ Function.Surjective (W.map π) ∧
        ∀ x, W.map π x = 0 ↔ ∃ y, W.map ι y = x)
    (hdex : W.DelF.card = PD.p - 1 → ∃ d : O, d * (W.DelF.card : O) = 1)
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.P5W W) (h6 : Formalism.MainNotions.DeltaInvariantLattices.WachSaturationExactness W) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9W W)
    (hA : CaseA W) (hζ : ∃ ζ : LL, IsPrimitiveRoot ζ PD.p)
    (hOd : ∃ _ : IsDomain O, IsDiscreteValuationRing O ∧ IsFractionRing O LL)
    (T : LocLat G Qp LL O) (hT : IsCrys PD T.ρ) (Mi hi : ZMod n → ℕ) (a N : ℕ)
    (hJY : ∀ (Y : LocLat G Qp LL O) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (Qp := Qp) (O := O) ι π → IsCrys PD Y.ρ → Formalism.MainNotions.DeltaInvariantLattices.JumpsLet W Y Mi hi)
    (hK : ∀ (Y : LocLat G Qp LL O) (ι : LatHom T.L Y.L) (π : LatHom Y.L W.one.L),
      IsSESLat (Qp := Qp) (O := O) ι π → IsCrys PD Y.ρ → ∀ i : ZMod n,
        Kills W π i (lp W N) ∧ Kills W π i (qp W ^ a))
    (c : G → T.V) (hc : c ∈ latticeFiniteCocycles PD T.L) :
    ∃ (y z : W.DD T) (μ ν : ZMod n → W.DD T) (h : (y, z) ∈ W.wachCocyclesDelta T) (hc' : c ∈ latticeCocycles T.L),
      W.clK T ⟨(y, z), h⟩ = Submodule.Quotient.mk (⟨c, hc'⟩ : ↥(latticeCocycles T.L)) ∧
        extDataOne_Rel W T Mi hi a N y z μ ν := by
  have hs : W.s = 1 := hA.2.1
  have hp2 : PD.p ≠ 2 := hA.2.2
  have hgK : W.gamK = W.gam := W.gamK_eq_one hs hp2
  have hcard : W.DelF.card = PD.p - 1 := by
    rw [(h9 T hT hs hp2).1, finrank_eq_one_case_A W hA, Nat.div_one]
  obtain ⟨d, hd⟩ := hdex hcard
  have hcZ : c ∈ latticeCocycles T.L := (Submodule.mem_inf.1 hc).1
  obtain ⟨Y, ι, π, hY, hext⟩ := hExt T c hT hc
  obtain ⟨hOc, -, e, he, hspan, hφe, hγe⟩ := hOne
  have hses := hext.1
  obtain ⟨hinj, hsurj, hker⟩ := hEx T Y W.one ι π hses
  have hsat : ∀ x, W.map ι x ∈ W.N Y → x ∈ W.N T := (h6.2.2 T Y W.one ι π hT hY hOc hses).2.2.2.1
  have hπι : ∀ x, W.map π (W.map ι x) = 0 := fun x => (hker _).2 ⟨x, rfl⟩
  obtain ⟨u, hu⟩ := hH hs hp2 T Y ι π hT hY c hcZ hext e ⟨hspan, hφe, hγe⟩
  obtain ⟨h9T, hmT⟩ := uniformizer_ring_and_module_clauses W h9 hA T hT
  obtain ⟨-, hmY⟩ := uniformizer_ring_and_module_clauses W h9 hA Y hY
  obtain ⟨-, hmO⟩ := uniformizer_ring_and_module_clauses W h9 hA W.one hOc
  have R := lifta_ring_of W h9T
  have hqΔ : qp W ∈ W.AΔ := lifta_qΔ W R.πΔ
  have hγdef : ∀ (T' : LocLat G Qp LL O) (x : W.DD T'), W.γ T' x = W.γD T' W.gam x := fun _ _ => rfl

  obtain ⟨e', he'd⟩ : ∃ e' : W.DD W.one, e' = ((u⁻¹ : Oˣ) : O) • e := ⟨_, rfl⟩
  have hφe' : W.φD W.one e' = e' := by rw [he'd, map_smul, hφe]
  have hγe' : ∀ g, W.γD W.one g e' = e' := fun g => by rw [he'd, map_smul, hγe]
  have hspan' : W.N W.one = Submodule.span (LetA O n) {e'} := by
    rw [hspan, he'd, ← algebraMap_smul (LetA O n) ((u⁻¹ : Oˣ) : O) e,
      Submodule.span_singleton_smul_eq ((u⁻¹).isUnit.map (algebraMap O (LetA O n)))]

  obtain ⟨X₀, hX₀⟩ := hsurj e'
  obtain ⟨X, hXd⟩ : ∃ X : W.DD Y, X = lifta_avg W Y d X₀ := ⟨_, rfl⟩
  have hXΔ : ∀ δ ∈ W.DelF, W.γD Y δ X = X := by rw [hXd]; exact lifta_avg_inv W Y d X₀
  have hXπ : W.map π X = e' := by
    rw [hXd, lifta_avg_map, hX₀]; exact lifta_avg_fix W W.one d hd e' (fun δ _ => hγe' δ)
  have hφX : W.map π (W.φD Y X - X) = 0 := by rw [map_sub, W.map_φ, hXπ, hφe', sub_self]
  have hγX : W.map π (W.γD Y W.gamK X - X) = 0 := by rw [map_sub, W.map_γ, hXπ, hγe', sub_self]
  obtain ⟨y, hy⟩ := (hker _).1 hφX
  obtain ⟨z, hz⟩ := (hker _).1 hγX
  have hz' : W.map ι z = W.γD Y W.gam X - X := by rw [hz, hgK]
  have hyΔ : ∀ δ ∈ W.DelF, W.γD T δ y = y := fun δ hδ => hinj (by
    rw [W.map_γ, hy, map_sub, ← W.φγ_comm, hXΔ δ hδ])
  have hzΔ : ∀ δ ∈ W.DelF, W.γD T δ z = z := fun δ hδ => hinj (by
    rw [W.map_γ, hz, map_sub, ← W.γD_mul, mul_comm, W.γD_mul, hXΔ δ hδ])
  have hcoc : (W.γD T W.gam y - y) - (W.φD T z - z) = 0 := hinj (by
    simp only [map_sub, W.map_γ, W.map_φ, hy, hz', W.φγ_comm, map_zero]
    abel)
  have hZ : (y, z) ∈ W.wachCocyclesDelta T := by
    rw [lifta_mem_Z1DΔ]
    refine ⟨?_, fun δ hδ => ⟨hyΔ δ hδ, hzΔ δ hδ⟩⟩
    rw [hgK]
    exact (liftb_mem_Z1D W T y z).2 hcoc
  have hcl : W.clK T ⟨(y, z), hZ⟩ = Submodule.Quotient.mk (⟨c, hcZ⟩ : ↥(latticeCocycles T.L)) := by
    rw [hu X ((u⁻¹ : Oˣ) : O) hXΔ (by rw [hXπ, he'd]) y z hZ hy hz, Units.mul_inv, one_smul]

  have he'N : e' ∈ W.N W.one := by
    rw [hspan']
    exact Submodule.mem_span_singleton_self e'
  have hKY := hK Y ι π hses hY
  have hlift : ∀ (i : ZMod n) (b : LetA O n), Kills W π i b → b ∈ W.AΔ →
      ∃ ε : W.DD Y, ε ∈ W.NΔ Y ∧ (letE i : LetA O n) • ε = ε ∧
        W.map π ε = b • (letE i : LetA O n) • e' := by
    intro i b hb hbΔ
    have hy0 : (letE i : LetA O n) • e' ∈ W.Nl W.one i :=
      extDataOne_mem_Nl W W.one i _ ((W.N W.one).smul_mem _ he'N) (idempotent_smul_smul W W.one i e')
    obtain ⟨ε₀, hε₀, hε₀π⟩ := Submodule.mem_map.1 (hb _ hy0)
    obtain ⟨m0, hm0, hm0e⟩ := Submodule.mem_map.1 hε₀
    have hε₀e : ε₀ = (letE i : LetA O n) • m0 := by
      rw [← hm0e, LinearMap.smul_apply (letE i : LetA O n) (LinearMap.id : W.DD Y →ₗ[LetA O n] W.DD Y) m0,
        LinearMap.id_apply]
    have h1 : W.map π ε₀ = b • (letE i : LetA O n) • e' := hε₀π
    refine ⟨lifta_avg W Y d ε₀, lifta_avg_N W Y d ε₀ (by rw [hε₀e]; exact (W.N Y).smul_mem _ hm0), ?_, ?_⟩
    · rw [← lifta_avg_smul W Y d _ (fun δ _ => gammaA_letter_idempotent W δ i), hε₀e, idempotent_smul_smul]
    · rw [lifta_avg_map, h1]
      refine lifta_avg_fix W W.one d hd _ (fun δ hδ => ?_)
      rw [gammaD_semilinear, hbΔ δ hδ, gammaD_idempotent_smul, hγe']
  have hlpΔ : lp W N ∈ W.AΔ := fun δ _ => gammaA_natCast_pow W δ N
  choose ε hεΔ hεl hεπ using fun i => hlift i (lp W N) (hKY i).1 hlpΔ
  choose x' hx'Δ hx'l hx'π using fun i => hlift i (qp W ^ a) (hKY i).2 (W.AΔ.pow_mem hqΔ a)
  have hεπ'' : ∀ j, W.map π (ε j) = ((PD.p : ℕ) : LetA O n) ^ N • (letE j : LetA O n) • e' := hεπ

  have hμex : ∀ i, ∃ m : W.DD T, W.map ι m = ε i - ((PD.p : ℕ) : LetA O n) ^ N • (letE i : LetA O n) • X :=
    fun i => (hker _).1 (by rw [map_sub, liftb_map_smul, liftb_map_smul, hXπ, hεπ'' i, sub_self])
  have hνex : ∀ i, ∃ m : W.DD T, W.map ι m = x' i - qp W ^ a • (letE i : LetA O n) • X := fun i =>
    (hker _).1 (by rw [map_sub, liftb_map_smul, liftb_map_smul, hXπ, hx'π i, sub_self])
  choose μ hμ using hμex
  choose ν hν using hνex
  refine ⟨y, z, μ, ν, hZ, hcZ, hcl, fun i => ?_⟩
  have hY5 := h5 Y Mi hi hY (hJY Y ι π hses hY)
  have hεNl : ∀ j, ε j ∈ W.Nl Y j := fun j => extDataOne_mem_Nl W Y j _ (hεΔ j).1 (hεl j)
  have hqaΔ : ∀ δ ∈ W.DelF, W.γA δ (qp W ^ a) = qp W ^ a := W.AΔ.pow_mem hqΔ a

  have hDLμ : DL W T i (μ i) := by
    refine ⟨hinj ?_, fun δ hδ => hinj ?_⟩
    · rw [liftb_map_smul, hμ i, smul_sub, hεl i,
        smul_comm (letE i : LetA O n) (((PD.p : ℕ) : LetA O n) ^ N), idempotent_smul_smul]
    · rw [W.map_γ, hμ i, map_sub, gammaD_semilinear, gammaA_natCast_pow, gammaD_idempotent_smul, hXΔ δ hδ,
        (hεΔ i).2 δ hδ]
  have hDLν : DL W T i (ν i) := by
    refine ⟨hinj ?_, fun δ hδ => hinj ?_⟩
    · rw [liftb_map_smul, hν i, smul_sub, hx'l i, smul_comm (letE i : LetA O n) (qp W ^ a),
        idempotent_smul_smul]
    · rw [W.map_γ, hν i, map_sub, gammaD_semilinear, hqaΔ δ hδ, gammaD_idempotent_smul, hXΔ δ hδ, (hx'Δ i).2 δ hδ]

  have h3 : InPN W T 1 (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • z) + (W.γ T (μ i) - μ i)) := by
    obtain ⟨w, hw, hwe⟩ := hmY.2 (ε i) (hεΔ i)
    have hπw : W.map π w = 0 := by
      apply extDataOne_π₀_cancel W R
      rw [← liftb_map_smul, ← hwe, map_sub, hγdef, W.map_γ, hεπ'' i, gammaD_semilinear, gammaA_natCast_pow,
        gammaD_idempotent_smul, hγe', sub_self]
    obtain ⟨t, ht⟩ := (hker _).1 hπw
    have htN : t ∈ W.N T := hsat t (by rw [ht]; exact hw.1)
    have htΔ : ∀ δ ∈ W.DelF, W.γD T δ t = t := fun δ hδ => hinj (by rw [W.map_γ, ht, hw.2 δ hδ])
    refine ⟨t, htN, htΔ, hinj ?_⟩
    rw [pow_one, liftb_map_smul W ι W.π₀ t, ht, ← hwe]
    simp only [natCast_pow_smul_eq_algebra W T N, map_add, map_sub, liftb_map_smul, hγdef, W.map_γ, hz', hμ i,
      gammaD_semilinear, gammaA_natCast_pow, gammaA_letter_idempotent, smul_sub]
    abel

  have hw4 : W.map ι (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • y) + W.φD T (μ (i - 1)) - μ i) =
      W.φD Y (ε (i - 1)) - ε i := by
    simp only [natCast_pow_smul_eq_algebra W T N, map_add, map_sub, liftb_map_smul, W.map_φ, hy, hμ, liftb_φ_smul,
      frobeniusA_natCast_pow, wmap_φA_letE, smul_sub]
    abel
  have h4 : qp W ^ Mi i • (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • y) + W.φD T (μ (i - 1)) - μ i) ∈
      W.N T := hsat _ (by
    rw [liftb_map_smul, hw4, smul_sub]
    exact sub_mem (extDataOne_Qqp W R hs _ _ _ (hY5.1 i _ (hεNl (i - 1))))
      ((W.N Y).smul_mem _ (hεΔ i).1))
  have h5' : ∃ s : ℕ, ((PD.p : ℕ) : O) ^ s • (qp W ^ hi i •
      (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • y) + W.φD T (μ (i - 1)) - μ i)) ∈
        pullJ W T (i - 1) 1 := by
    refine ⟨N, ?_⟩
    have hxY : qp W ^ hi i • (W.φD Y (ε (i - 1)) - ε i) ∈ Formalism.MainNotions.DeltaInvariantLattices.φspan W Y (W.Nl Y (i - 1)) := by
      rw [smul_sub]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨ε (i - 1), hεNl (i - 1), rfl⟩))
        (extDataOne_Qqp W R hs _ _ _ (hY5.2.1 i _ (hεNl i)))
    obtain ⟨p, hp, β, hβe, hβ0⟩ := pullback_span_of_exact W ι π hY hOc hker hsat hinj W.π₀ hmT e' hspan' i N
      (ε (i - 1)) (hεΔ (i - 1)).1 (hεπ'' (i - 1)) _ hxY
    have hβz : β • W.φD Y (ε (i - 1)) = 0 := by
      have hπ0 : W.map π (((PD.p : ℕ) : LetA O n) ^ N • (qp W ^ hi i • (W.φD Y (ε (i - 1)) - ε i))) = 0 := by
        rw [← hw4, ← liftb_map_smul, ← liftb_map_smul, hπι]
      rw [hβe, map_add, hπι, zero_add, liftb_map_smul, W.map_φ, hεπ'' (i - 1), liftb_φ_smul,
        frobeniusA_natCast_pow, frobenius_idempotent_shift, hφe', smul_smul, smul_smul] at hπ0
      by_cases he'0 : e' = 0
      · rw [hβ0 he'0, zero_smul]
      · have h1 := (basis_vector_eq_zero_or_torsionFree W e' hspan' W.π₀ hmO).resolve_left he'0 _ hπ0
        have h2 : β * (letE i : LetA O n) = 0 := eq_zero_of_natCast_pow_mul hζ hOd N _ (by rw [← h1]; ring)
        have h3 : W.φD Y (ε (i - 1)) = (letE i : LetA O n) • W.φD Y (ε (i - 1)) := by
          conv_lhs => rw [← hεl (i - 1)]
          exact frobenius_idempotent_shift W Y i _
        rw [h3, smul_smul, h2, zero_smul]
    have hfin : W.map ι (((PD.p : ℕ) : O) ^ N • (qp W ^ hi i •
        (((PD.p : ℕ) : O) ^ N • ((letE i : LetA O n) • y) + W.φD T (μ (i - 1)) - μ i))) = W.map ι p := by
      rw [natCast_pow_smul_eq_algebra W T N (qp W ^ hi i • _), liftb_map_smul, liftb_map_smul, hw4, hβe, hβz, add_zero]
    rw [hinj hfin]
    exact hp
  have h6' : ((PD.p : ℕ) : O) ^ N • ν i - qp W ^ a • μ i ∈ W.N T := hsat _ (by
    rw [natCast_pow_smul_eq_algebra W T N, map_sub, liftb_map_smul, liftb_map_smul, hν i, hμ i, smul_sub, smul_sub,
      smul_comm (((PD.p : ℕ) : LetA O n) ^ N) (qp W ^ a) ((letE i : LetA O n) • X), sub_sub_sub_cancel_right]
    exact sub_mem ((W.N Y).smul_mem _ (hx'Δ i).1) ((W.N Y).smul_mem _ (hεΔ i).1))
  exact ⟨hDLμ, hDLν, h3, h4, h5', h6'⟩
end Formalism.MainNotions.RamifiedCoefficientChains.Sh
