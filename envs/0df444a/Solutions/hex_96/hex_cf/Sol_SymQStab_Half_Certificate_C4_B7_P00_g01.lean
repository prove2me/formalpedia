-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:35:15.097157+00:00
-- url     : https://prove2.me/submissions/a47a3439-49f8-4b2c-a051-39163d39b098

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_5_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 9731001 18057372) (.lf 9692990 18009858)) (.lf 12974669 24139248)) (.spT (.spC (.spT (.lf 8007454 14936292) (.lf 9669378 17957972)) (.spT (.lf 7983926 14888347) (.lf 9640967 17901149))) (.lf 12930386 24038032))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 9568728 17793146) (.spT (.lf 7947318 14737872) (.lf 9596762 17811835))) (.lf 12892603 23937277)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p2 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7927920 14693682) (.lf 9573337 17760142)) (.spT (.lf 7908640 14649920) (.lf 9550055 17708922))) (.lf 12848622 23836750)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p3 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7893224 14606240) (.lf 9531440 17659279)) (.spT (.lf 7874010 14567267) (.lf 9508238 17612875))) (.lf 12804847 23743028)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p4 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7855544 14530383) (.lf 9485940 17568848)) (.spT (.lf 7840379 14481311) (.lf 9467627 17513910))) (.lf 12767406 23643185)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p5 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7788008 14405411) (.lf 9448957 17468940)) (.spT (.lf 7802259 14414603) (.lf 9421596 17432458))) (.lf 12717631 23556077)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p6 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7713492 14290116) (.lf 9403114 17375512)) (.spT (.lf 7691113 14253598) (.lf 9375832 17330043))) (.lf 12680408 23463022)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p7 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7676148 14222183) (.lf 9357590 17292643)) (.spT (.lf 7653834 14176704) (.lf 9330388 17238238))) (.lf 12643474 23371488)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p8 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7638871 14141484) (.lf 9312147 17197033)) (.spT (.lf 7624038 14102213) (.lf 9294065 17151828))) (.lf 12606504 23285226)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p9 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7609075 14067038) (.lf 9275824 17110668)) (.spT (.lf 7586891 14021826) (.lf 9248781 17056582))) (.lf 12569535 23199037)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p10 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7579453 13999082) (.lf 9239714 17030863)) (.spT (.lf 7557334 13958495) (.lf 9212750 16981429))) (.lf 12532782 23119405)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p11 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7542781 13850562) (.lf 9195009 16939510)) (.spT (.lf 7528078 13811773) (.lf 9177085 16894700))) (.lf 12496456 23028329)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p12 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7513396 13777269) (.lf 9159187 16854183)) (.spT (.lf 7491405 13750531) (.lf 9132380 16818440))) (.lf 12459917 22943071)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p13 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7476781 13710414) (.lf 9114552 16772333)) (.spT (.lf 7462164 13671852) (.lf 9096733 16727785))) (.lf 12423437 22870122)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_5_p14 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7447610 13639487) (.lf 9078992 16689461)) (.spT (.lf 7433036 13601038) (.lf 9061225 16645043))) (.lf 12387076 22785279)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_5 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 9731001 18057372) (.lf 9692990 18009858)) (.lf 12974669 24139248)) (.spT (.spC (.spT (.lf 8007454 14936292) (.lf 9669378 17957972)) (.spT (.lf 7983926 14888347) (.lf 9640967 17901149))) (.lf 12930386 24038032))) (.spC (.spT (.spC (.lf 9568728 17793146) (.spT (.lf 7947318 14737872) (.lf 9596762 17811835))) (.lf 12892603 23937277)) (.spT (.spC (.spT (.lf 7927920 14693682) (.lf 9573337 17760142)) (.spT (.lf 7908640 14649920) (.lf 9550055 17708922))) (.lf 12848622 23836750)))) (.spC (.spC (.spT (.spC (.spT (.lf 7893224 14606240) (.lf 9531440 17659279)) (.spT (.lf 7874010 14567267) (.lf 9508238 17612875))) (.lf 12804847 23743028)) (.spT (.spC (.spT (.lf 7855544 14530383) (.lf 9485940 17568848)) (.spT (.lf 7840379 14481311) (.lf 9467627 17513910))) (.lf 12767406 23643185))) (.spC (.spT (.spC (.spT (.lf 7788008 14405411) (.lf 9448957 17468940)) (.spT (.lf 7802259 14414603) (.lf 9421596 17432458))) (.lf 12717631 23556077)) (.spT (.spC (.spT (.lf 7713492 14290116) (.lf 9403114 17375512)) (.spT (.lf 7691113 14253598) (.lf 9375832 17330043))) (.lf 12680408 23463022))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7676148 14222183) (.lf 9357590 17292643)) (.spT (.lf 7653834 14176704) (.lf 9330388 17238238))) (.lf 12643474 23371488)) (.spT (.spC (.spT (.lf 7638871 14141484) (.lf 9312147 17197033)) (.spT (.lf 7624038 14102213) (.lf 9294065 17151828))) (.lf 12606504 23285226))) (.spC (.spT (.spC (.spT (.lf 7609075 14067038) (.lf 9275824 17110668)) (.spT (.lf 7586891 14021826) (.lf 9248781 17056582))) (.lf 12569535 23199037)) (.spT (.spC (.spT (.lf 7579453 13999082) (.lf 9239714 17030863)) (.spT (.lf 7557334 13958495) (.lf 9212750 16981429))) (.lf 12532782 23119405)))) (.spC (.spC (.spT (.spC (.spT (.lf 7542781 13850562) (.lf 9195009 16939510)) (.spT (.lf 7528078 13811773) (.lf 9177085 16894700))) (.lf 12496456 23028329)) (.spT (.spC (.spT (.lf 7513396 13777269) (.lf 9159187 16854183)) (.spT (.lf 7491405 13750531) (.lf 9132380 16818440))) (.lf 12459917 22943071))) (.spC (.spT (.spC (.spT (.lf 7476781 13710414) (.lf 9114552 16772333)) (.spT (.lf 7462164 13671852) (.lf 9096733 16727785))) (.lf 12423437 22870122)) (.spT (.spC (.spT (.lf 7447610 13639487) (.lf 9078992 16689461)) (.spT (.lf 7433036 13601038) (.lf 9061225 16645043))) (.lf 12387076 22785279)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p1 c4_B7_sub_5_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p3 c4_B7_sub_5_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p5 c4_B7_sub_5_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p7 c4_B7_sub_5_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p9 c4_B7_sub_5_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p11 c4_B7_sub_5_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B7_sub_5_p13 c4_B7_sub_5_p14))))

private theorem c4_B7_sub_6_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 29109329 56685811) (.lf 29109329 56685811)) (.spC (.lf 28105559 54343681) (.lf 28105559 54343681))) (.spC (.spC (.lf 27515044 52621539) (.lf 27515044 52621539)) (.spC (.lf 26929617 51131362) (.lf 26929617 51131362)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_6_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 26579348 50023097) (.lf 26579348 50023097)) (.spC (.lf 26218775 49044400) (.lf 26218775 49044400))) (.spC (.spC (.lf 25964505 48282087) (.lf 25964505 48282087)) (.spC (.lf 25737631 47576255) (.lf 25737631 47576255)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_6 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 29109329 56685811) (.lf 29109329 56685811)) (.spC (.lf 28105559 54343681) (.lf 28105559 54343681))) (.spC (.spC (.lf 27515044 52621539) (.lf 27515044 52621539)) (.spC (.lf 26929617 51131362) (.lf 26929617 51131362)))) (.spC (.spC (.spC (.lf 26579348 50023097) (.lf 26579348 50023097)) (.spC (.lf 26218775 49044400) (.lf 26218775 49044400))) (.spC (.spC (.lf 25964505 48282087) (.lf 25964505 48282087)) (.spC (.lf 25737631 47576255) (.lf 25737631 47576255))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B7_sub_6_p0 c4_B7_sub_6_p1)

private theorem c4_B7_sub_7_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 47835939 93549271) (.lf 47835939 93549271)) (.spC (.lf 47095731 91236121) (.lf 47095731 91236121))) (.spC (.spC (.lf 46548435 89412751) (.lf 46548435 89412751)) (.spC (.lf 46140910 87963773) (.lf 46140910 87963773)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_7_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 45879408 86818269) (.lf 45879408 86818269)) (.spC (.lf 45700715 85880131) (.lf 45700715 85880131))) (.spC (.spC (.lf 45566913 85121905) (.lf 45566913 85121905)) (.spC (.lf 45522458 84455072) (.lf 45522458 84455072)))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_7 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 47835939 93549271) (.lf 47835939 93549271)) (.spC (.lf 47095731 91236121) (.lf 47095731 91236121))) (.spC (.spC (.lf 46548435 89412751) (.lf 46548435 89412751)) (.spC (.lf 46140910 87963773) (.lf 46140910 87963773)))) (.spC (.spC (.spC (.lf 45879408 86818269) (.lf 45879408 86818269)) (.spC (.lf 45700715 85880131) (.lf 45700715 85880131))) (.spC (.spC (.lf 45566913 85121905) (.lf 45566913 85121905)) (.spC (.lf 45522458 84455072) (.lf 45522458 84455072))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B7_sub_7_p0 c4_B7_sub_7_p1)

private theorem c4_B7_sub_8_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 85213275 168078682) (.lf 85213275 168078682)) (.spC (.lf 84715437 165506519) (.lf 84715437 165506519))) (.spC (.lf 84386367 162787762) (.lf 84386367 162787762))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_8_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 84386367 160485142) (.lf 84386367 160485142)) (.spC (.lf 84716646 158998885) (.lf 84716646 158998885))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_8 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 85213275 168078682) (.lf 85213275 168078682)) (.spC (.lf 84715437 165506519) (.lf 84715437 165506519))) (.spC (.lf 84386367 162787762) (.lf 84386367 162787762))) (.spC (.spC (.lf 84386367 160485142) (.lf 84386367 160485142)) (.spC (.lf 84716646 158998885) (.lf 84716646 158998885)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B7_sub_8_p0 c4_B7_sub_8_p1)

private theorem c4_B7_sub_9_p0 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 135086112 268913668) (.lf 159364261 319337517)) (.lf 159364261 317781225)) (.spC (.lf 159830693 313272383) (.lf 159830693 313272383))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_9_p1 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.lf 161084306 310914514) (.lf 161084306 310914514)) (.spC (.lf 162505638 309651108) (.lf 162505638 309651108))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_9 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 135086112 268913668) (.lf 159364261 319337517)) (.lf 159364261 317781225)) (.spC (.lf 159830693 313272383) (.lf 159830693 313272383))) (.spC (.spC (.lf 161084306 310914514) (.lf 161084306 310914514)) (.spC (.lf 162505638 309651108) (.lf 162505638 309651108)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B7_sub_9_p0 c4_B7_sub_9_p1)

theorem c4_B7_sub_10 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 256567271 523010266) (.lf 305494053 628023847)) (.spT (.lf 258575625 517711480) (.lf 307885396 622344408))) (.spC (.spT (.lf 262711637 515006372) (.lf 311361940 619604524)) (.lf 313350985 618992511))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_11 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 497368763 1051837247) (.lf 589474090 1270587398)) (.spT (.lf 509655541 1045327531) (.lf 604036197 1264762555))) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_12 :
    evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 960738232 2153977770) (.lf 1117949943 2590676966)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 9731001 18057372) (.lf 9692990 18009858)) (.lf 12974669 24139248)) (.spT (.spC (.spT (.lf 8007454 14936292) (.lf 9669378 17957972)) (.spT (.lf 7983926 14888347) (.lf 9640967 17901149))) (.lf 12930386 24038032))) (.spC (.spT (.spC (.lf 9568728 17793146) (.spT (.lf 7947318 14737872) (.lf 9596762 17811835))) (.lf 12892603 23937277)) (.spT (.spC (.spT (.lf 7927920 14693682) (.lf 9573337 17760142)) (.spT (.lf 7908640 14649920) (.lf 9550055 17708922))) (.lf 12848622 23836750)))) (.spC (.spC (.spT (.spC (.spT (.lf 7893224 14606240) (.lf 9531440 17659279)) (.spT (.lf 7874010 14567267) (.lf 9508238 17612875))) (.lf 12804847 23743028)) (.spT (.spC (.spT (.lf 7855544 14530383) (.lf 9485940 17568848)) (.spT (.lf 7840379 14481311) (.lf 9467627 17513910))) (.lf 12767406 23643185))) (.spC (.spT (.spC (.spT (.lf 7788008 14405411) (.lf 9448957 17468940)) (.spT (.lf 7802259 14414603) (.lf 9421596 17432458))) (.lf 12717631 23556077)) (.spT (.spC (.spT (.lf 7713492 14290116) (.lf 9403114 17375512)) (.spT (.lf 7691113 14253598) (.lf 9375832 17330043))) (.lf 12680408 23463022))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7676148 14222183) (.lf 9357590 17292643)) (.spT (.lf 7653834 14176704) (.lf 9330388 17238238))) (.lf 12643474 23371488)) (.spT (.spC (.spT (.lf 7638871 14141484) (.lf 9312147 17197033)) (.spT (.lf 7624038 14102213) (.lf 9294065 17151828))) (.lf 12606504 23285226))) (.spC (.spT (.spC (.spT (.lf 7609075 14067038) (.lf 9275824 17110668)) (.spT (.lf 7586891 14021826) (.lf 9248781 17056582))) (.lf 12569535 23199037)) (.spT (.spC (.spT (.lf 7579453 13999082) (.lf 9239714 17030863)) (.spT (.lf 7557334 13958495) (.lf 9212750 16981429))) (.lf 12532782 23119405)))) (.spC (.spC (.spT (.spC (.spT (.lf 7542781 13850562) (.lf 9195009 16939510)) (.spT (.lf 7528078 13811773) (.lf 9177085 16894700))) (.lf 12496456 23028329)) (.spT (.spC (.spT (.lf 7513396 13777269) (.lf 9159187 16854183)) (.spT (.lf 7491405 13750531) (.lf 9132380 16818440))) (.lf 12459917 22943071))) (.spC (.spT (.spC (.spT (.lf 7476781 13710414) (.lf 9114552 16772333)) (.spT (.lf 7462164 13671852) (.lf 9096733 16727785))) (.lf 12423437 22870122)) (.spT (.spC (.spT (.lf 7447610 13639487) (.lf 9078992 16689461)) (.spT (.lf 7433036 13601038) (.lf 9061225 16645043))) (.lf 12387076 22785279)))))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 29109329 56685811) (.lf 29109329 56685811)) (.spC (.lf 28105559 54343681) (.lf 28105559 54343681))) (.spC (.spC (.lf 27515044 52621539) (.lf 27515044 52621539)) (.spC (.lf 26929617 51131362) (.lf 26929617 51131362)))) (.spC (.spC (.spC (.lf 26579348 50023097) (.lf 26579348 50023097)) (.spC (.lf 26218775 49044400) (.lf 26218775 49044400))) (.spC (.spC (.lf 25964505 48282087) (.lf 25964505 48282087)) (.spC (.lf 25737631 47576255) (.lf 25737631 47576255))))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 47835939 93549271) (.lf 47835939 93549271)) (.spC (.lf 47095731 91236121) (.lf 47095731 91236121))) (.spC (.spC (.lf 46548435 89412751) (.lf 46548435 89412751)) (.spC (.lf 46140910 87963773) (.lf 46140910 87963773)))) (.spC (.spC (.spC (.lf 45879408 86818269) (.lf 45879408 86818269)) (.spC (.lf 45700715 85880131) (.lf 45700715 85880131))) (.spC (.spC (.lf 45566913 85121905) (.lf 45566913 85121905)) (.spC (.lf 45522458 84455072) (.lf 45522458 84455072))))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 85213275 168078682) (.lf 85213275 168078682)) (.spC (.lf 84715437 165506519) (.lf 84715437 165506519))) (.spC (.lf 84386367 162787762) (.lf 84386367 162787762))) (.spC (.spC (.lf 84386367 160485142) (.lf 84386367 160485142)) (.spC (.lf 84716646 158998885) (.lf 84716646 158998885)))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 135086112 268913668) (.lf 159364261 319337517)) (.lf 159364261 317781225)) (.spC (.lf 159830693 313272383) (.lf 159830693 313272383))) (.spC (.spC (.lf 161084306 310914514) (.lf 161084306 310914514)) (.spC (.lf 162505638 309651108) (.lf 162505638 309651108)))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 256567271 523010266) (.lf 305494053 628023847)) (.spT (.lf 258575625 517711480) (.lf 307885396 622344408))) (.spC (.spT (.lf 262711637 515006372) (.lf 311361940 619604524)) (.lf 313350985 618992511))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 497368763 1051837247) (.lf 589474090 1270587398)) (.spT (.lf 509655541 1045327531) (.lf 604036197 1264762555))) = true) ∧
    (evalC4Tree fn4_B7_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 960738232 2153977770) (.lf 1117949943 2590676966)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) :=
  ⟨c4_B7_sub_5, c4_B7_sub_6, c4_B7_sub_7, c4_B7_sub_8, c4_B7_sub_9, c4_B7_sub_10, c4_B7_sub_11, c4_B7_sub_12, c4_B7_bot_s0_2⟩
