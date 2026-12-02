-- Prove2me | solution 1 for Hlawka310.moving_310_tube
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:05:57.312+00:00
-- url     : https://prove2.me/submissions/3e12f93e-8a4e-42ce-b207-247e348f110c

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Theorems.hex_90.hex_0b.Thm_Hlawka310_movingContactCell0
import Theorems.hex_4f.hex_5a.Thm_Hlawka310_movingContactCell1
import Theorems.hex_84.hex_01.Thm_Hlawka310_movingContactCell2
import Theorems.hex_8f.hex_7a.Thm_Hlawka310_movingContactCell3
import Theorems.hex_51.hex_66.Thm_Hlawka310_movingContactCell4
import Theorems.hex_53.hex_8a.Thm_Hlawka310_movingContactCell5
import Theorems.hex_c7.hex_45.Thm_Hlawka310_movingContactCell6
import Theorems.hex_0b.hex_ef.Thm_Hlawka310_movingContactCell7
import Theorems.hex_54.hex_a0.Thm_Hlawka310_movingContactCell8
import Theorems.hex_27.hex_d7.Thm_Hlawka310_movingContactCell9
import Theorems.hex_62.hex_18.Thm_Hlawka310_movingContactCell10
import Theorems.hex_ee.hex_33.Thm_Hlawka310_movingContactCell11
import Theorems.hex_0f.hex_ef.Thm_Hlawka310_movingContactCell12
import Theorems.hex_b6.hex_4f.Thm_Hlawka310_movingContactCell13
import Theorems.hex_74.hex_26.Thm_Hlawka310_movingContactCell14
import Theorems.hex_d9.hex_41.Thm_Hlawka310_movingContactCell15
import Theorems.hex_92.hex_5a.Thm_Hlawka310_movingContactCell16
import Theorems.hex_0f.hex_75.Thm_Hlawka310_movingContactCell17
import Theorems.hex_1c.hex_07.Thm_Hlawka310_movingContactCell18
import Theorems.hex_37.hex_37.Thm_Hlawka310_movingContactCell19
import Theorems.hex_89.hex_e0.Thm_Hlawka310_movingContactCell20
import Theorems.hex_0b.hex_24.Thm_Hlawka310_movingContactCell21
import Theorems.hex_fc.hex_d6.Thm_Hlawka310_movingContactCell22
import Theorems.hex_81.hex_f5.Thm_Hlawka310_movingContactCell23
import Theorems.hex_4f.hex_4e.Thm_Hlawka310_movingContactCell24

theorem solution :
  ∀ p : ℝ, (31/10:ℝ)≤p → p≤16/5 → HlawkaSchatten.MiddlePrimal.Contact310At p := by
  intro p hL hU X hBox hMean
  by_cases h0 : p≤(388/125 : ℝ)
  · exact Hlawka310.movingContactCell0
      ⟨by simpa using hL,by simpa using h0⟩ X hBox hMean
  by_cases h1 : p≤(777/250 : ℝ)
  · exact Hlawka310.movingContactCell1
      ⟨by simpa using (not_le.mp h0).le,by simpa using h1⟩ X hBox hMean
  by_cases h2 : p≤(389/125 : ℝ)
  · exact Hlawka310.movingContactCell2
      ⟨by simpa using (not_le.mp h1).le,by simpa using h2⟩ X hBox hMean
  by_cases h3 : p≤(779/250 : ℝ)
  · exact Hlawka310.movingContactCell3
      ⟨by simpa using (not_le.mp h2).le,by simpa using h3⟩ X hBox hMean
  by_cases h4 : p≤(78/25 : ℝ)
  · exact Hlawka310.movingContactCell4
      ⟨by simpa using (not_le.mp h3).le,by simpa using h4⟩ X hBox hMean
  by_cases h5 : p≤(781/250 : ℝ)
  · exact Hlawka310.movingContactCell5
      ⟨by simpa using (not_le.mp h4).le,by simpa using h5⟩ X hBox hMean
  by_cases h6 : p≤(391/125 : ℝ)
  · exact Hlawka310.movingContactCell6
      ⟨by simpa using (not_le.mp h5).le,by simpa using h6⟩ X hBox hMean
  by_cases h7 : p≤(783/250 : ℝ)
  · exact Hlawka310.movingContactCell7
      ⟨by simpa using (not_le.mp h6).le,by simpa using h7⟩ X hBox hMean
  by_cases h8 : p≤(392/125 : ℝ)
  · exact Hlawka310.movingContactCell8
      ⟨by simpa using (not_le.mp h7).le,by simpa using h8⟩ X hBox hMean
  by_cases h9 : p≤(157/50 : ℝ)
  · exact Hlawka310.movingContactCell9
      ⟨by simpa using (not_le.mp h8).le,by simpa using h9⟩ X hBox hMean
  by_cases h10 : p≤(393/125 : ℝ)
  · exact Hlawka310.movingContactCell10
      ⟨by simpa using (not_le.mp h9).le,by simpa using h10⟩ X hBox hMean
  by_cases h11 : p≤(787/250 : ℝ)
  · exact Hlawka310.movingContactCell11
      ⟨by simpa using (not_le.mp h10).le,by simpa using h11⟩ X hBox hMean
  by_cases h12 : p≤(394/125 : ℝ)
  · exact Hlawka310.movingContactCell12
      ⟨by simpa using (not_le.mp h11).le,by simpa using h12⟩ X hBox hMean
  by_cases h13 : p≤(789/250 : ℝ)
  · exact Hlawka310.movingContactCell13
      ⟨by simpa using (not_le.mp h12).le,by simpa using h13⟩ X hBox hMean
  by_cases h14 : p≤(79/25 : ℝ)
  · exact Hlawka310.movingContactCell14
      ⟨by simpa using (not_le.mp h13).le,by simpa using h14⟩ X hBox hMean
  by_cases h15 : p≤(791/250 : ℝ)
  · exact Hlawka310.movingContactCell15
      ⟨by simpa using (not_le.mp h14).le,by simpa using h15⟩ X hBox hMean
  by_cases h16 : p≤(396/125 : ℝ)
  · exact Hlawka310.movingContactCell16
      ⟨by simpa using (not_le.mp h15).le,by simpa using h16⟩ X hBox hMean
  by_cases h17 : p≤(793/250 : ℝ)
  · exact Hlawka310.movingContactCell17
      ⟨by simpa using (not_le.mp h16).le,by simpa using h17⟩ X hBox hMean
  by_cases h18 : p≤(397/125 : ℝ)
  · exact Hlawka310.movingContactCell18
      ⟨by simpa using (not_le.mp h17).le,by simpa using h18⟩ X hBox hMean
  by_cases h19 : p≤(159/50 : ℝ)
  · exact Hlawka310.movingContactCell19
      ⟨by simpa using (not_le.mp h18).le,by simpa using h19⟩ X hBox hMean
  by_cases h20 : p≤(398/125 : ℝ)
  · exact Hlawka310.movingContactCell20
      ⟨by simpa using (not_le.mp h19).le,by simpa using h20⟩ X hBox hMean
  by_cases h21 : p≤(797/250 : ℝ)
  · exact Hlawka310.movingContactCell21
      ⟨by simpa using (not_le.mp h20).le,by simpa using h21⟩ X hBox hMean
  by_cases h22 : p≤(399/125 : ℝ)
  · exact Hlawka310.movingContactCell22
      ⟨by simpa using (not_le.mp h21).le,by simpa using h22⟩ X hBox hMean
  by_cases h23 : p≤(799/250 : ℝ)
  · exact Hlawka310.movingContactCell23
      ⟨by simpa using (not_le.mp h22).le,by simpa using h23⟩ X hBox hMean
  exact Hlawka310.movingContactCell24
      ⟨by simpa using (not_le.mp h23).le,by simpa using hU⟩ X hBox hMean


#print axioms solution
