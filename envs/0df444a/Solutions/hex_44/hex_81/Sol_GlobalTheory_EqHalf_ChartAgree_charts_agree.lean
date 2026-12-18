-- Prove2me | solution 1 for GlobalTheory.EqHalf.ChartAgree.charts_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T01:21:56.178481+00:00
-- url     : https://prove2.me/submissions/cf32a459-7cd2-4e01-899b-f4054e4c8ac1

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_73.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LengthLetters
import Definitions.hex_51.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisTorsionChars
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullResult
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_ec.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FactorAffineOpenOfClosedPointMem
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalHeightPrimeIntegrality
import Theorems.hex_9d.hex_e3.Thm_GlobalTheory_EqHalf_ChartAgree_norm_sub_le
import Theorems.hex_16.hex_fc.Thm_GlobalTheory_EqHalf_ChartAgree_supN_sub_le
import Theorems.hex_ea.hex_59.Thm_GlobalTheory_EqHalf_ChartAgree_uAt_tan
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_51.hex_e9.Thm_GlobalTheory_LocM_SharedLaws_isProper_toroidalModel_structureMap
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx GlobalTheory.ConstLat
open scoped Classical
open GlobalTheory.EqHalf
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EqHalf GlobalTheory.EqHalf.ChartAgree
namespace GlobalTheory.EqHalf.ChartAgree
theorem _root_.solution : Hypotheses2 → HypothesesH → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ScholzeWeinsteinB → GlobalTheory.Published.PrismaticDieudonnePerfd →
    ∀ (D : D7) (O : Setup D), O.Core → ∀ (T : Finset ℕ) (R : ℝ), 2 ≤ R → ∀ p : ℕ, p.Prime → p ∈ T → ∀ (c : O.s.Comp)
    (b : Module.Basis (Fin (D.R.f * O.N + D.R.f * O.N)) ℤ O.S.Dw.La) (n : ℕ), 3 ≤ n →
    ∀ (v : HeightOneSpectrum (𝓞 D.what₂.LL)) (hp : (resP v).Prime) (e : Ext v) (y : AlgPt (O.Φ.C c).Y) (Ch : Type)
    (inC : Ch → Prop) (M : Ch → Matrix (Fin (D.R.f * O.N + D.R.f * O.N)) (Fin (D.R.f * O.N)) (AlgebraicClosure D.what₂.LL)),
    resP v = p → PtData O c b n hp e y inC M → ∀ k : ℕ, k + 3 ≤ n → ∀ a a', inC a → inC a' → ∀ u : Fin (D.R.f * O.N) → AlgebraicClosure D.what₂.LL,
      supN e.w ((M a).mulVec u) ≤ 1 → supN e.w ((M a').mulVec u - (M a).mulVec u) ≤ e.w (p : AlgebraicClosure D.what₂.LL) ^ k := by
  intro _ _ _ _ _ D O _ T R _ p _ _ c b n _ v hp e y Ch inC M hv hP k hk a a' ha ha' u hu
  rw [← hv]
  haveI : Fact (resP v).Prime := ⟨hp⟩
  obtain ⟨xO, χ, hx, hχ, -, -, hM⟩ := hP
  haveI := GlobalTheory.Toroidal.isProper_toroidalModel_structureMap O.s.T.Z
  haveI : IsLocallyNoetherian O.s.T.Z.X := LocallyOfFiniteType.isLocallyNoetherian O.s.T.Z.s
  have hX : O.s.T.Z.X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from O.s.T.Z.s]; infer_instance⟩
  exact supN_sub_le e (fun z hz j => norm_sub_le hX (by omega) hχ (fun l => hx ▸ uAt_tan O c e y l)
    (hM a ha) (hM a' ha') z hz j) u hu
end GlobalTheory.EqHalf.ChartAgree
