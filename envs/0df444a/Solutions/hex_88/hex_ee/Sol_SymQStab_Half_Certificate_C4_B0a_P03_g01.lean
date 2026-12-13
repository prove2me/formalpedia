-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P03_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:18.838034+00:00
-- url     : https://prove2.me/submissions/bb2cadbf-ccd9-4698-92cc-02ebca3710d6

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0a_sub_55_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 57390722 58317670) (.lf 57390722 58317670)) (.lf 75540434 75540434)) (.spT (.spC (.lf 57250745 58049065) (.lf 57250745 58049065)) (.lf 75408234 75408234))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 57139131 57905749) (.lf 57139131 57905749)) (.lf 75293693 75293693)) (.spT (.spC (.lf 57027640 57794761) (.lf 57027640 57794761)) (.lf 75195179 75195179))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56788243 57555974) (.lf 56788243 57555974)) (.lf 75111244 75111244)) (.spT (.spC (.lf 56577095 57345202) (.lf 56577095 57345202)) (.lf 75040604 75040604))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 56521925 57258327) (.lf 56521925 57258327)) (.lf 74982112 74982112)) (.spT (.spC (.lf 56439170 57175946) (.spT (.lf 52276411 52276411) (.lf 56439170 57175946))) (.lf 74934744 74934744))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52219951 52219951) (.lf 56385125 57122068)) (.spT (.lf 52166092 52166092) (.lf 56357594 57094536))) (.lf 74897583 74897583)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52114732 52114732) (.lf 56302584 57039776)) (.spT (.lf 52065774 52065774) (.lf 56275079 56984766))) (.lf 74869801 74869801)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 52019127 52019127) (.lf 56247628 56967528)) (.spT (.lf 51974705 51974705) (.lf 56192644 56912545))) (.lf 74850656 74850656)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51932425 51932425) (.lf 56147813 56880840)) (.spT (.lf 51892207 51892207) (.lf 56120397 56853424))) (.lf 74839476 74839476)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51853977 51853977) (.lf 56102528 56826205)) (.spT (.lf 51817662 51817662) (.lf 56047848 56771525))) (.lf 74835653 74835653)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51783195 51783195) (.lf 56038243 56744149)) (.spT (.lf 51750510 51750510) (.lf 56010854 56716760))) (.lf 74838634 74838634)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51719544 51719544) (.lf 55993153 56699059)) (.spT (.lf 51690238 51690238) (.lf 55965826 56671732))) (.lf 74847918 74847918)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_55_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51662534 51662534) (.lf 55938513 56644543)) (.spT (.lf 51636379 51636379) (.lf 55938513 56644543))) (.lf 74863048 74863048)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_55 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 57390722 58317670) (.lf 57390722 58317670)) (.lf 75540434 75540434)) (.spT (.spC (.lf 57250745 58049065) (.lf 57250745 58049065)) (.lf 75408234 75408234))) (.spC (.spT (.spC (.lf 57139131 57905749) (.lf 57139131 57905749)) (.lf 75293693 75293693)) (.spT (.spC (.lf 57027640 57794761) (.lf 57027640 57794761)) (.lf 75195179 75195179)))) (.spC (.spC (.spT (.spC (.lf 56788243 57555974) (.lf 56788243 57555974)) (.lf 75111244 75111244)) (.spT (.spC (.lf 56577095 57345202) (.lf 56577095 57345202)) (.lf 75040604 75040604))) (.spC (.spT (.spC (.lf 56521925 57258327) (.lf 56521925 57258327)) (.lf 74982112 74982112)) (.spT (.spC (.lf 56439170 57175946) (.spT (.lf 52276411 52276411) (.lf 56439170 57175946))) (.lf 74934744 74934744))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 52219951 52219951) (.lf 56385125 57122068)) (.spT (.lf 52166092 52166092) (.lf 56357594 57094536))) (.lf 74897583 74897583)) (.spT (.spC (.spT (.lf 52114732 52114732) (.lf 56302584 57039776)) (.spT (.lf 52065774 52065774) (.lf 56275079 56984766))) (.lf 74869801 74869801))) (.spC (.spT (.spC (.spT (.lf 52019127 52019127) (.lf 56247628 56967528)) (.spT (.lf 51974705 51974705) (.lf 56192644 56912545))) (.lf 74850656 74850656)) (.spT (.spC (.spT (.lf 51932425 51932425) (.lf 56147813 56880840)) (.spT (.lf 51892207 51892207) (.lf 56120397 56853424))) (.lf 74839476 74839476)))) (.spC (.spC (.spT (.spC (.spT (.lf 51853977 51853977) (.lf 56102528 56826205)) (.spT (.lf 51817662 51817662) (.lf 56047848 56771525))) (.lf 74835653 74835653)) (.spT (.spC (.spT (.lf 51783195 51783195) (.lf 56038243 56744149)) (.spT (.lf 51750510 51750510) (.lf 56010854 56716760))) (.lf 74838634 74838634))) (.spC (.spT (.spC (.spT (.lf 51719544 51719544) (.lf 55993153 56699059)) (.spT (.lf 51690238 51690238) (.lf 55965826 56671732))) (.lf 74847918 74847918)) (.spT (.spC (.spT (.lf 51662534 51662534) (.lf 55938513 56644543)) (.spT (.lf 51636379 51636379) (.lf 55938513 56644543))) (.lf 74863048 74863048)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) c4_B0a_sub_55_p0 c4_B0a_sub_55_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) c4_B0a_sub_55_p2 c4_B0a_sub_55_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) c4_B0a_sub_55_p4 c4_B0a_sub_55_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) c4_B0a_sub_55_p6 c4_B0a_sub_55_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) c4_B0a_sub_55_p8 c4_B0a_sub_55_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) c4_B0a_sub_55_p10 c4_B0a_sub_55_p11))))

private theorem c4_B0a_sub_56_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51611720 51611720) (.lf 55911785 56618076)) (.spT (.lf 51588506 51588506) (.lf 55911785 56590762))) (.lf 74883607 74883607)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51566691 51566691) (.lf 55884471 56590762)) (.spT (.lf 51546227 51546227) (.lf 55884471 56563448))) (.lf 74909213 74909213)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51527072 51527072) (.lf 55884457 56590764)) (.spT (.lf 51509183 51509183) (.lf 55857143 56536136))) (.lf 74939518 74939518)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51492518 51492518) (.lf 55857103 56531487)) (.spT (.lf 51477041 51477041) (.lf 55829776 56531487))) (.lf 74974201 74974201)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51462712 51462712) (.lf 55820833 56522404)) (.spT (.lf 51449497 51449497) (.lf 55820833 56495200))) (.lf 75012968 75012968)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51437361 51437361) (.lf 55820872 56495116)) (.spT (.lf 51426270 51426270) (.lf 55793656 56467900))) (.lf 75055549 75055549)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51416194 51416194) (.lf 55793656 56467900)) (.spT (.lf 51407100 51407100) (.lf 55793656 56495116))) (.lf 75101693 75101693)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51398961 51398961) (.lf 55820912 56495032)) (.spT (.lf 51391746 51391746) (.lf 55820912 56495032))) (.lf 75151171 75151171)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51385430 51385430) (.lf 55820753 56494795)) (.spT (.lf 51379986 51379986) (.lf 55820753 56494795))) (.lf 75203769 75203769)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51375388 51375388) (.lf 55820753 56494671)) (.spT (.lf 51371612 51371612) (.lf 55820753 56494671))) (.lf 75259292 75259292)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51368635 51368635) (.lf 55820779 56494573)) (.spT (.lf 51366433 51366433) (.lf 55820779 56494573))) (.lf 75317557 75317557)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51364985 51364985) (.lf 55820753 56494422)) (.spT (.lf 51364270 51364270) (.lf 55848036 56494422))) (.lf 75378395 75378395)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p12 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51364267 51364267) (.lf 55848009 56521569)) (.spT (.lf 51364956 51364956) (.lf 55848009 56521569))) (.lf 75441649 75441649)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p13 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51366319 51366319) (.lf 55875252 56516639)) (.spT (.lf 51368337 51368337) (.lf 55875252 56543962))) (.lf 75507174 75507174)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p14 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51370993 51370993) (.lf 55875185 56543784)) (.spT (.lf 51374269 51374269) (.lf 55902521 56543784))) (.lf 75574833 75574833)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_56_p15 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 51378148 51378148) (.lf 55929778 56570790)) (.spT (.lf 51382615 51382615) (.lf 55902415 56570790))) (.lf 75644501 75644501)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_56 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51611720 51611720) (.lf 55911785 56618076)) (.spT (.lf 51588506 51588506) (.lf 55911785 56590762))) (.lf 74883607 74883607)) (.spT (.spC (.spT (.lf 51566691 51566691) (.lf 55884471 56590762)) (.spT (.lf 51546227 51546227) (.lf 55884471 56563448))) (.lf 74909213 74909213))) (.spC (.spT (.spC (.spT (.lf 51527072 51527072) (.lf 55884457 56590764)) (.spT (.lf 51509183 51509183) (.lf 55857143 56536136))) (.lf 74939518 74939518)) (.spT (.spC (.spT (.lf 51492518 51492518) (.lf 55857103 56531487)) (.spT (.lf 51477041 51477041) (.lf 55829776 56531487))) (.lf 74974201 74974201)))) (.spC (.spC (.spT (.spC (.spT (.lf 51462712 51462712) (.lf 55820833 56522404)) (.spT (.lf 51449497 51449497) (.lf 55820833 56495200))) (.lf 75012968 75012968)) (.spT (.spC (.spT (.lf 51437361 51437361) (.lf 55820872 56495116)) (.spT (.lf 51426270 51426270) (.lf 55793656 56467900))) (.lf 75055549 75055549))) (.spC (.spT (.spC (.spT (.lf 51416194 51416194) (.lf 55793656 56467900)) (.spT (.lf 51407100 51407100) (.lf 55793656 56495116))) (.lf 75101693 75101693)) (.spT (.spC (.spT (.lf 51398961 51398961) (.lf 55820912 56495032)) (.spT (.lf 51391746 51391746) (.lf 55820912 56495032))) (.lf 75151171 75151171))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51385430 51385430) (.lf 55820753 56494795)) (.spT (.lf 51379986 51379986) (.lf 55820753 56494795))) (.lf 75203769 75203769)) (.spT (.spC (.spT (.lf 51375388 51375388) (.lf 55820753 56494671)) (.spT (.lf 51371612 51371612) (.lf 55820753 56494671))) (.lf 75259292 75259292))) (.spC (.spT (.spC (.spT (.lf 51368635 51368635) (.lf 55820779 56494573)) (.spT (.lf 51366433 51366433) (.lf 55820779 56494573))) (.lf 75317557 75317557)) (.spT (.spC (.spT (.lf 51364985 51364985) (.lf 55820753 56494422)) (.spT (.lf 51364270 51364270) (.lf 55848036 56494422))) (.lf 75378395 75378395)))) (.spC (.spC (.spT (.spC (.spT (.lf 51364267 51364267) (.lf 55848009 56521569)) (.spT (.lf 51364956 51364956) (.lf 55848009 56521569))) (.lf 75441649 75441649)) (.spT (.spC (.spT (.lf 51366319 51366319) (.lf 55875252 56516639)) (.spT (.lf 51368337 51368337) (.lf 55875252 56543962))) (.lf 75507174 75507174))) (.spC (.spT (.spC (.spT (.lf 51370993 51370993) (.lf 55875185 56543784)) (.spT (.lf 51374269 51374269) (.lf 55902521 56543784))) (.lf 75574833 75574833)) (.spT (.spC (.spT (.lf 51378148 51378148) (.lf 55929778 56570790)) (.spT (.lf 51382615 51382615) (.lf 55902415 56570790))) (.lf 75644501 75644501)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p0 c4_B0a_sub_56_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p2 c4_B0a_sub_56_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p4 c4_B0a_sub_56_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p6 c4_B0a_sub_56_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p8 c4_B0a_sub_56_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p10 c4_B0a_sub_56_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p12 c4_B0a_sub_56_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) c4_B0a_sub_56_p14 c4_B0a_sub_56_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 57390722 58317670) (.lf 57390722 58317670)) (.lf 75540434 75540434)) (.spT (.spC (.lf 57250745 58049065) (.lf 57250745 58049065)) (.lf 75408234 75408234))) (.spC (.spT (.spC (.lf 57139131 57905749) (.lf 57139131 57905749)) (.lf 75293693 75293693)) (.spT (.spC (.lf 57027640 57794761) (.lf 57027640 57794761)) (.lf 75195179 75195179)))) (.spC (.spC (.spT (.spC (.lf 56788243 57555974) (.lf 56788243 57555974)) (.lf 75111244 75111244)) (.spT (.spC (.lf 56577095 57345202) (.lf 56577095 57345202)) (.lf 75040604 75040604))) (.spC (.spT (.spC (.lf 56521925 57258327) (.lf 56521925 57258327)) (.lf 74982112 74982112)) (.spT (.spC (.lf 56439170 57175946) (.spT (.lf 52276411 52276411) (.lf 56439170 57175946))) (.lf 74934744 74934744))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 52219951 52219951) (.lf 56385125 57122068)) (.spT (.lf 52166092 52166092) (.lf 56357594 57094536))) (.lf 74897583 74897583)) (.spT (.spC (.spT (.lf 52114732 52114732) (.lf 56302584 57039776)) (.spT (.lf 52065774 52065774) (.lf 56275079 56984766))) (.lf 74869801 74869801))) (.spC (.spT (.spC (.spT (.lf 52019127 52019127) (.lf 56247628 56967528)) (.spT (.lf 51974705 51974705) (.lf 56192644 56912545))) (.lf 74850656 74850656)) (.spT (.spC (.spT (.lf 51932425 51932425) (.lf 56147813 56880840)) (.spT (.lf 51892207 51892207) (.lf 56120397 56853424))) (.lf 74839476 74839476)))) (.spC (.spC (.spT (.spC (.spT (.lf 51853977 51853977) (.lf 56102528 56826205)) (.spT (.lf 51817662 51817662) (.lf 56047848 56771525))) (.lf 74835653 74835653)) (.spT (.spC (.spT (.lf 51783195 51783195) (.lf 56038243 56744149)) (.spT (.lf 51750510 51750510) (.lf 56010854 56716760))) (.lf 74838634 74838634))) (.spC (.spT (.spC (.spT (.lf 51719544 51719544) (.lf 55993153 56699059)) (.spT (.lf 51690238 51690238) (.lf 55965826 56671732))) (.lf 74847918 74847918)) (.spT (.spC (.spT (.lf 51662534 51662534) (.lf 55938513 56644543)) (.spT (.lf 51636379 51636379) (.lf 55938513 56644543))) (.lf 74863048 74863048)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51611720 51611720) (.lf 55911785 56618076)) (.spT (.lf 51588506 51588506) (.lf 55911785 56590762))) (.lf 74883607 74883607)) (.spT (.spC (.spT (.lf 51566691 51566691) (.lf 55884471 56590762)) (.spT (.lf 51546227 51546227) (.lf 55884471 56563448))) (.lf 74909213 74909213))) (.spC (.spT (.spC (.spT (.lf 51527072 51527072) (.lf 55884457 56590764)) (.spT (.lf 51509183 51509183) (.lf 55857143 56536136))) (.lf 74939518 74939518)) (.spT (.spC (.spT (.lf 51492518 51492518) (.lf 55857103 56531487)) (.spT (.lf 51477041 51477041) (.lf 55829776 56531487))) (.lf 74974201 74974201)))) (.spC (.spC (.spT (.spC (.spT (.lf 51462712 51462712) (.lf 55820833 56522404)) (.spT (.lf 51449497 51449497) (.lf 55820833 56495200))) (.lf 75012968 75012968)) (.spT (.spC (.spT (.lf 51437361 51437361) (.lf 55820872 56495116)) (.spT (.lf 51426270 51426270) (.lf 55793656 56467900))) (.lf 75055549 75055549))) (.spC (.spT (.spC (.spT (.lf 51416194 51416194) (.lf 55793656 56467900)) (.spT (.lf 51407100 51407100) (.lf 55793656 56495116))) (.lf 75101693 75101693)) (.spT (.spC (.spT (.lf 51398961 51398961) (.lf 55820912 56495032)) (.spT (.lf 51391746 51391746) (.lf 55820912 56495032))) (.lf 75151171 75151171))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 51385430 51385430) (.lf 55820753 56494795)) (.spT (.lf 51379986 51379986) (.lf 55820753 56494795))) (.lf 75203769 75203769)) (.spT (.spC (.spT (.lf 51375388 51375388) (.lf 55820753 56494671)) (.spT (.lf 51371612 51371612) (.lf 55820753 56494671))) (.lf 75259292 75259292))) (.spC (.spT (.spC (.spT (.lf 51368635 51368635) (.lf 55820779 56494573)) (.spT (.lf 51366433 51366433) (.lf 55820779 56494573))) (.lf 75317557 75317557)) (.spT (.spC (.spT (.lf 51364985 51364985) (.lf 55820753 56494422)) (.spT (.lf 51364270 51364270) (.lf 55848036 56494422))) (.lf 75378395 75378395)))) (.spC (.spC (.spT (.spC (.spT (.lf 51364267 51364267) (.lf 55848009 56521569)) (.spT (.lf 51364956 51364956) (.lf 55848009 56521569))) (.lf 75441649 75441649)) (.spT (.spC (.spT (.lf 51366319 51366319) (.lf 55875252 56516639)) (.spT (.lf 51368337 51368337) (.lf 55875252 56543962))) (.lf 75507174 75507174))) (.spC (.spT (.spC (.spT (.lf 51370993 51370993) (.lf 55875185 56543784)) (.spT (.lf 51374269 51374269) (.lf 55902521 56543784))) (.lf 75574833 75574833)) (.spT (.spC (.spT (.lf 51378148 51378148) (.lf 55929778 56570790)) (.spT (.lf 51382615 51382615) (.lf 55902415 56570790))) (.lf 75644501 75644501)))))) = true) :=
  ⟨c4_B0a_sub_55, c4_B0a_sub_56⟩
