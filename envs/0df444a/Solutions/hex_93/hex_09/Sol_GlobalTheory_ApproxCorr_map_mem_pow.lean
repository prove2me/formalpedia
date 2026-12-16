-- Prove2me | solution 1 for GlobalTheory.ApproxCorr.map_mem_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:41:57.19485+00:00
-- url     : https://prove2.me/submissions/b1eea82b-3ae5-4469-990b-c40bd74b421b

import Mathlib
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrdGeOfForall
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_e9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealOfFlatStalkPullback
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferWithFunction
import Definitions.hex_c5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNoetherianRingAdicCompletionOfNoetherian
import Definitions.hex_9d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkGenerizationGermCompat
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChevalleyExistsLeSupMaximalIdealPowOfAntitoneStatement
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanSupPowOfForallCompleteDvrLocalTestStatement
import Definitions.hex_85.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermMemIdealSheafStalkOfClosedFibreUnivClosedStatement
import Definitions.hex_1c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCorrectionApproximateIdealSections
import Theorems.hex_73.hex_5b.Thm_GlobalTheory_ResidueGalois_map_maximalIdeal_le
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory IsLocalRing ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Poinc
open GlobalTheory GlobalTheory.ApproxCorr
namespace GlobalTheory.ApproxCorr
theorem _root_.solution {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ]
    {n : ℕ} {a : A} (h : a ∈ maximalIdeal A ^ n) : φ a ∈ maximalIdeal B ^ n := by
  have h1 := Ideal.mem_map_of_mem φ h
  rw [Ideal.map_pow] at h1
  exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le φ) n h1
end GlobalTheory.ApproxCorr
